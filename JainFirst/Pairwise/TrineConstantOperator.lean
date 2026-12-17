module

public import JainFirst.Pairwise.TrineArcOperator
public import JainFirst.Native.StripAnalysis.StripConstantAngleInverse
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-! The completed constant-chord operator in the tangent and two normal trine blocks. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Pairwise

open Native.StripAnalysis NativeInterface.V2 Simplification14
open Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae
  stripFibreTransport stripFibreTransport_ae stripFibreTargetTransport)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "qN" => BoundedContinuousFunction.const ℝ (Real.pi / 2)

/-- At a critical chord the real-trace tangent block has constant potential
`a`; the two normal blocks are the unperturbed transverse-angle operators. -/
@[expose] def trineConstantScalarJet (a : ℝ) (i : Fin 3) (v : ℂ × ℂ × ℂ) : ℂ :=
  v.2.1 + Complex.I * v.2.2 + (if i = 0 then a else 0) • v.1

private def trineConstantScalarOperator (a δ : ℝ) (i : Fin 3) :
    StripW1p δ (trineArcScalarPlanes i) 4 →L[ℝ] StripLp (E := ℂ) 4 :=
  Fin.cases (motive := fun i ↦ StripW1p δ (trineArcScalarPlanes i) 4 →L[ℝ] StripLp (E := ℂ) 4)
    (scalarStripOperator (BoundedContinuousFunction.const ℝ a) δ 4)
    (fun _ ↦ stripConstantPrincipal scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4) i

private theorem trineConstantScalarOperator_ae (a δ : ℝ) (i : Fin 3)
    (b : StripW1p δ (trineArcScalarPlanes i) 4) :
    trineConstantScalarOperator a δ i b =ᵐ[μ]
      fun z ↦ trineConstantScalarJet a i (b.val z) := by
  cases i using Fin.cases with
  | zero =>
    change scalarStripOperator (BoundedContinuousFunction.const ℝ a) δ 4 b =ᵐ[μ] _
    filter_upwards [scalarStripOperator_ae (BoundedContinuousFunction.const ℝ a) δ 4 b] with z hz
    exact hz.trans (by simp only [trineConstantScalarJet, ite_true,
      BoundedContinuousFunction.const_apply])
  | succ i =>
    change stripConstantPrincipal scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4 b =ᵐ[μ] _
    have hJ (v : ℂ) : scalarStripComplexStructure v = Complex.I * v :=
      TauCeti.AlmostComplexStructure.ofComplexModule_apply v
    filter_upwards [stripConstantPrincipal_ae scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4 b]
      with z hz
    exact hz.trans (by simp only [trineConstantScalarJet, ite_eq_right i.succ_ne_zero,
      zero_smul, add_zero, hJ])

private theorem half_pi_le_constant_normal_mode_gap (k : ℤ) :
    Real.pi / 2 ≤ |scalarStripModeRate k + Real.pi / 2| := by
  unfold scalarStripModeRate
  rcases le_or_gt 0 k with hk | hk
  · have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
    have h := mul_nonneg Real.pi_pos.le hk'
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]
    linarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h := mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    rw [abs_of_nonpos (by linarith [Real.pi_pos])]
    linarith

/-- The tangent mode nearest zero is the constant mode whenever its potential
has magnitude at most half the first nonzero real-boundary frequency. This
applies to both critical signs `a = ε` and `a = -ε`. -/
theorem abs_le_trineConstant_mode_gap {a : ℝ} (ha : 2 * |a| ≤ Real.pi) (k : ℤ) :
    |a| ≤ |scalarStripModeRate k + a| := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hrate : scalarStripModeRate k ≤ -Real.pi := by
      unfold scalarStripModeRate
      nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
    calc
      |a| ≤ -(scalarStripModeRate k + a) := by linarith [le_abs_self a]
      _ ≤ |scalarStripModeRate k + a| := neg_le_abs _
  · simp [scalarStripModeRate]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hrate : Real.pi ≤ scalarStripModeRate k := by
      unfold scalarStripModeRate
      nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
    calc
      |a| ≤ scalarStripModeRate k + a := by linarith [neg_le_abs a]
      _ ≤ |scalarStripModeRate k + a| := le_abs_self _

/-- The actual weighted completion with the trine boundary planes and the
displayed constant diagonal residual has a bounded inverse throughout the
common tangent and normal modal gaps. Its Fredholm index is zero. -/
theorem trineConstant_regular_of_weight_gap {a δ : ℝ} (hδ : 0 ≤ δ)
    (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + a|) (hNormal : δ < Real.pi / 2)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : V ≃L[ℝ] (Fin 3 → ℂ)) (P : Bool → ℝ → Submodule ℝ V)
    (hA : ∀ side s, MapsTo A (P side s) (stripPiPlanes trineArcScalarPlanes side s))
    (hB : ∀ side s, MapsTo A.symm (stripPiPlanes trineArcScalarPlanes side s) (P side s))
    (D : StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4)
    (hD : ∀ b : StripW1p δ P 4, ∀ᵐ z ∂μ, ∀ i : Fin 3,
      A (D b z) i = trineConstantScalarJet a i
        (A (b.val z).1 i, A (b.val z).2.1 i, A (b.val z).2.2 i)) :
    D.IsInvertible ∧ D.index = 0 := by
  let d := trineConstantScalarOperator a δ
  have hFactors (i : Fin 3) : (d i).IsInvertible := by
    cases i using Fin.cases with
    | zero => exact isInvertible_scalarStripOperator_const_of_weight_gap a hδ hGap
    | succ i =>
      exact isInvertible_scalarStripAngled_const_of_weight_gap (Real.pi / 2) hδ
        (fun k ↦ hNormal.trans_le (half_pi_le_constant_normal_mode_gap k))
  let Pπ := stripPiPlanes trineArcScalarPlanes
  let eF := stripFibreTransport A δ P Pπ hA hB 4
  let tF := stripFibreTargetTransport A 4
  let eπ := stripPiSourceEquiv δ trineArcScalarPlanes 4
  let tπ := stripPiTargetEquiv (V := fun _ : Fin 3 ↦ ℂ) 4
  let e := eF.trans eπ
  let t := tF.trans tπ
  let F := ContinuousLinearMap.piMap d
  have hEq : t.toContinuousLinearMap.comp D = F.comp e.toContinuousLinearMap := by
    ext1 b
    ext1 i
    apply Lp.ext
    change (tπ (tF (D b)) i) =ᵐ[μ] d i (eπ (eF b) i)
    filter_upwards [stripPiTargetEquiv_ae 4 (tF (D b)) i,
      A.toContinuousLinearMap.coeFn_compLpL (D b),
      stripFibreTransport_ae A δ P Pπ hA hB 4 b,
      stripPiSourceEquiv_ae δ trineArcScalarPlanes 4 (eF b) i,
      trineConstantScalarOperator_ae a δ i (eπ (eF b) i), hD b] with z hT hTF hEF hE hFi hb
    change tF (D b) z = A (D b z) at hTF
    change (eF b).val z = _ at hEF
    change (eπ (eF b) i).val z = _ at hE
    change d i (eπ (eF b) i) z = _ at hFi
    rw [hT, hTF, hFi, hE, hEF]
    exact hb i
  have hEval (b : StripW1p δ P 4) (i : Fin 3) : t (D b) i = d i (e b i) := by
    exact congrFun (DFunLike.congr_fun hEq b) i
  let : ∀ i : Fin 3, CompleteSpace (StripW1p δ (trineArcScalarPlanes i) 4) :=
    fun _ ↦ Submodule.topologicalClosure.completeSpace _
  have hF := (fredholm_index_piMap d (fun i ↦ (hFactors i).isFredholm)).1
  have hBijective : Bijective D := by
    constructor
    · intro x y hxy
      apply e.injective
      funext i
      apply (hFactors i).bijective.injective
      rw [← hEval, ← hEval, hxy]
    · intro y
      choose x hx using fun i : Fin 3 ↦ (hFactors i).bijective.surjective (t y i)
      refine ⟨e.symm x, t.injective ?_⟩
      funext i
      rw [hEval, e.apply_symm_apply, hx]
  have hInvertible : D.IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
      ⟨(ContinuousLinearMap.isFredholm_iff_of_comp_eq e t hEq).mpr hF, hBijective⟩
  exact ⟨hInvertible, D.index_eq_zero_of_bijective hBijective⟩

/-- In particular, both critical tangent signs `±ε` are regular for every
nonnegative weight smaller than `ε`, provided `2ε ≤ π`. -/
theorem trineConstant_regular {a δ : ℝ} (hδ : 0 ≤ δ)
    (hπ : 2 * |a| ≤ Real.pi) (hsmall : δ < |a|)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : V ≃L[ℝ] (Fin 3 → ℂ)) (P : Bool → ℝ → Submodule ℝ V)
    (hA : ∀ side s, MapsTo A (P side s) (stripPiPlanes trineArcScalarPlanes side s))
    (hB : ∀ side s, MapsTo A.symm (stripPiPlanes trineArcScalarPlanes side s) (P side s))
    (D : StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4)
    (hD : ∀ b : StripW1p δ P 4, ∀ᵐ z ∂μ, ∀ i : Fin 3,
      A (D b z) i = trineConstantScalarJet a i
        (A (b.val z).1 i, A (b.val z).2.1 i, A (b.val z).2.2 i)) :
    D.IsInvertible ∧ D.index = 0 := by
  exact trineConstant_regular_of_weight_gap hδ
    (fun k ↦ hsmall.trans_le (abs_le_trineConstant_mode_gap hπ k))
    (hsmall.trans_le (by linarith)) A P hA hB D hD

end JainFirst.Pairwise
