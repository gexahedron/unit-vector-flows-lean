module

public import JainFirst.Pairwise.BalancedArcRegularity
public import JainFirst.Native.StripAnalysis.StripConstantAngleInverse
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-! The completed strip operator of the tangent and two normal trine blocks. -/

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

/-- The tangent factor has real trace on both edges. Each normal factor has
real trace below and imaginary trace above. -/
@[expose] def trineArcScalarPlanes : Fin 3 → Bool → ℝ → Submodule ℝ ℂ :=
  Fin.cases scalarStripRealPlanes (fun _ ↦ scalarStripAngledPlanes qN)

@[simp] theorem trineArcScalarPlanes_false (i : Fin 3) (s : ℝ) :
    trineArcScalarPlanes i false s = scalarStripRealLine := by
  cases i using Fin.cases <;> rfl

theorem trineArcScalarPlanes_true (i : Fin 3) (s : ℝ) :
    trineArcScalarPlanes i true s =
      if i = 0 then scalarStripRealLine else Submodule.span ℝ {Complex.I} := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have hAngle : scalarStripAngleVector (Real.pi / 2) = -Complex.I := by
      simpa only [scalarStripAngleVector, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat, ← neg_div] using Complex.exp_neg_pi_div_two_mul_I
    simp only [trineArcScalarPlanes, Fin.cases_succ, scalarStripAngledPlanes_true,
      BoundedContinuousFunction.const_apply, hAngle, ite_eq_right i.succ_ne_zero]
    simpa only [Set.neg_singleton] using Submodule.span_neg (R := ℝ) ({Complex.I} : Set ℂ)

theorem trineArcScalarPlanes_false_mem (i : Fin 3) (s : ℝ) (v : ℂ) :
    v ∈ trineArcScalarPlanes i false s ↔ v.im = 0 := by
  rw [trineArcScalarPlanes_false, mem_scalarStripRealLine]

theorem trineArcScalarPlanes_true_mem (i : Fin 3) (s : ℝ) (v : ℂ) :
    v ∈ trineArcScalarPlanes i true s ↔ if i = 0 then v.im = 0 else v.re = 0 := by
  rw [trineArcScalarPlanes_true]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi, mem_scalarStripRealLine]
  · simp only [ite_eq_right hi, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      simp [Complex.real_smul, Complex.mul_re]
    · intro hv
      refine ⟨v.im, Complex.ext ?_ ?_⟩
      · simp [Complex.real_smul, Complex.mul_re, hv]
      · simp [Complex.real_smul, Complex.mul_im]

/-- The diagonal residual in raw weighted jet coordinates `(value, ∂s, ∂t)`. -/
@[expose] def trineArcScalarJet (ε : ℝ) (i : Fin 3) (s : ℝ) (v : ℂ × ℂ × ℂ) : ℂ :=
  v.2.1 + Complex.I * v.2.2 + (if i = 0 then ε * Real.tanh (ε * s) else 0) • v.1

private def trineArcScalarOperator (ε : ℝ) (hε : 0 ≤ ε) (δ : ℝ) (i : Fin 3) :
    StripW1p δ (trineArcScalarPlanes i) 4 →L[ℝ] StripLp (E := ℂ) 4 :=
  Fin.cases (motive := fun i ↦ StripW1p δ (trineArcScalarPlanes i) 4 →L[ℝ] StripLp (E := ℂ) 4)
    (scalarStripOperator (balancedPotentialBCF ε hε) δ 4)
    (fun _ ↦ stripConstantPrincipal scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4) i

private theorem trineArcScalarOperator_ae (ε : ℝ) (hε : 0 ≤ ε) (δ : ℝ) (i : Fin 3)
    (b : StripW1p δ (trineArcScalarPlanes i) 4) :
    trineArcScalarOperator ε hε δ i b =ᵐ[μ] fun z ↦ trineArcScalarJet ε i z.1 (b.val z) := by
  cases i using Fin.cases with
  | zero =>
    change scalarStripOperator (balancedPotentialBCF ε hε) δ 4 b =ᵐ[μ] _
    filter_upwards [scalarStripOperator_ae (balancedPotentialBCF ε hε) δ 4 b] with z hz
    exact hz.trans (by simp only [trineArcScalarJet, ite_true, balancedPotentialBCF_apply])
  | succ i =>
    change stripConstantPrincipal scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4 b =ᵐ[μ] _
    have hJ (v : ℂ) : scalarStripComplexStructure v = Complex.I * v :=
      TauCeti.AlmostComplexStructure.ofComplexModule_apply v
    filter_upwards [stripConstantPrincipal_ae scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4 b]
      with z hz
    exact hz.trans (by simp only [trineArcScalarJet, ite_eq_right i.succ_ne_zero, zero_smul, add_zero, hJ])

private theorem half_pi_le_normal_mode_gap (k : ℤ) :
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

/-- For every sufficiently small nonnegative weight, the completed operator
with the exact trine boundary planes and diagonal jet formula is Fredholm,
surjective, and of index one. The weight threshold depends only on the tangent
potential parameter. -/
theorem trineArc_regular {ε : ℝ} (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ η > (0 : ℝ), ∀ (δ : ℝ), 0 ≤ δ → δ < η →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (A : V ≃L[ℝ] (Fin 3 → ℂ)) (P : Bool → ℝ → Submodule ℝ V),
        (∀ side s, MapsTo A (P side s) (stripPiPlanes trineArcScalarPlanes side s)) →
        (∀ side s, MapsTo A.symm (stripPiPlanes trineArcScalarPlanes side s) (P side s)) →
        ∀ (D : StripW1p δ P 4 →L[ℝ] StripLp (E := V) 4),
          (∀ b : StripW1p δ P 4, ∀ᵐ z ∂μ, ∀ i : Fin 3,
            A (D b z) i = trineArcScalarJet ε i z.1
              (A (b.val z).1 i, A (b.val z).2.1 i, A (b.val z).2.2 i)) →
          D.IsFredholm ∧ Surjective D ∧ D.index = 1 := by
  obtain ⟨η, hη, hTan⟩ := balancedTangent_regular hε hπ
  refine ⟨min η (Real.pi / 2), lt_min hη (half_pos Real.pi_pos), ?_⟩
  intro δ hδ hsmall V _ _ _ A P hA hB D hD
  obtain ⟨hTanGap, hNormGap⟩ := lt_min_iff.mp hsmall
  let N := stripConstantPrincipal scalarStripComplexStructure δ (scalarStripAngledPlanes qN) 4
  have hNormal : N.IsInvertible := isInvertible_scalarStripAngled_const_of_weight_gap (Real.pi / 2) hδ
    (fun k ↦ hNormGap.trans_le (half_pi_le_normal_mode_gap k))
  let d := trineArcScalarOperator ε hε.le δ
  have hFactors (i : Fin 3) : (d i).IsFredholm ∧ Surjective (d i) ∧
      (d i).index = (if i = 0 then (1 : ℤ) else 0) := by
    cases i using Fin.cases with
    | zero => exact hTan δ hδ hTanGap
    | succ i =>
      change N.IsFredholm ∧ Surjective N ∧ N.index = _
      rw [ite_eq_right i.succ_ne_zero]
      exact ⟨hNormal.isFredholm, hNormal.bijective.surjective,
        N.index_eq_zero_of_bijective hNormal.bijective⟩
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
      trineArcScalarOperator_ae ε hε.le δ i (eπ (eF b) i), hD b] with z hT hTF hEF hE hFi hb
    change tF (D b) z = A (D b z) at hTF
    change (eF b).val z = _ at hEF
    change (eπ (eF b) i).val z = _ at hE
    change d i (eπ (eF b) i) z = _ at hFi
    rw [hT, hTF, hFi, hE, hEF]
    exact hb i
  let : ∀ i : Fin 3, CompleteSpace (StripW1p δ (trineArcScalarPlanes i) 4) :=
    fun _ ↦ Submodule.topologicalClosure.completeSpace _
  obtain ⟨hF, hI⟩ := fredholm_index_piMap d (fun i ↦ (hFactors i).1)
  refine ⟨(ContinuousLinearMap.isFredholm_iff_of_comp_eq e t hEq).mpr hF, ?_, ?_⟩
  · intro y
    choose x hx using fun i : Fin 3 ↦ (hFactors i).2.1 (t y i)
    refine ⟨e.symm x, t.injective ?_⟩
    have he := DFunLike.congr_fun hEq (e.symm x)
    change t (D (e.symm x)) = F (e (e.symm x)) at he
    rw [e.apply_symm_apply] at he
    exact he.trans (funext hx)
  · calc
      D.index = (t.toContinuousLinearMap.comp D).index := (D.index_equiv_comp t).symm
      _ = (F.comp e.toContinuousLinearMap).index := congrArg ContinuousLinearMap.index hEq
      _ = F.index := F.index_comp_equiv e
      _ = ∑ i, (d i).index := hI
      _ = ∑ i : Fin 3, if i = 0 then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ (hFactors i).2.2
      _ = 1 := by simp

end JainFirst.Pairwise
