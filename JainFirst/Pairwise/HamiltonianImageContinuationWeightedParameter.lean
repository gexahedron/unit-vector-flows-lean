module

public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedSection
public import JainFirst.Pairwise.HamiltonianImageContinuationFiniteFamily
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import all TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-!
# Smooth finite Hamiltonian columns in the actual weighted state chart

A finite supported perturbation acts by a pointwise family of zeroth-order
columns, not by altering the native principal or the actual weighted domain.
The growing weight is integrated only over the prescribed compact core.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer

open JainFirst.Analysis NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- The compact full-width cutoff used only to integrate the real
perturbation column, not to change the section or the Hamiltonian. -/
def continuationWeightWindow (R : ℝ) : Set Point :=
  Icc (-R) R ×ˢ Icc (0 : ℝ) 1

theorem isCompact_continuationWeightWindow (R : ℝ) : IsCompact (continuationWeightWindow R) :=
  isCompact_Icc.prod isCompact_Icc

/-- On a compact source window the genuine growing weight belongs to the
actual scalar strip `L⁴` when extended by zero. -/
theorem memLp_continuationWeightWindow (δ R : ℝ) :
    MemLp ((continuationWeightWindow R).indicator (fun z : Point ↦ Real.exp (δ * |z.1|))) 4 μStrip := by
  let K := continuationWeightWindow R
  let ν := (μStrip).restrict K
  have hK : IsCompact K := isCompact_continuationWeightWindow R
  rw [memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
  let : IsFiniteMeasure ν :=
    ⟨by rw [show ν = (μStrip).restrict K from rfl, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact hK.measure_lt_top⟩
  have hf : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  have hfty : MemLp (fun z : Point ↦ Real.exp (δ * |z.1|)) ∞ ν := by
    refine memLp_top_of_bound hf.aestronglyMeasurable (Real.exp (|δ| * R)) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet (μ := μStrip)] with z hz
    have hs : |z.1| ≤ R := abs_le.mpr hz.1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self δ) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
  exact hfty.mono_exponent le_top

/-- The actual weighted scalar multiplier of the compact window. -/
def continuationWindowWeight (δ R : ℝ) : Lp ℝ 4 μStrip :=
  (memLp_continuationWeightWindow δ R).toLp _

theorem continuationWindowWeight_ae (δ R : ℝ) :
    continuationWindowWeight δ R =ᵐ[μStrip]
      (continuationWeightWindow R).indicator (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
  (memLp_continuationWeightWindow δ R).coeFn_toLp

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ProperSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A smooth finite-dimensional displaced column, evaluated at the actual
bounded feature field, is an actual `L⁴` equation vector. -/
def continuationWindowColumn (δ R : ℝ) (K : V → Y) (U : Set V)
    (hK : ContinuousOn K U) (x : Point →ᵇ V) : Lp Y 4 μStrip :=
  let e := ContinuousLinearMap.smulRightL ℝ ℝ Y (ContinuousLinearMap.id ℝ ℝ)
  let A := boundedOpenComposition (e ∘ K) U (e.continuous.comp_continuousOn hK) x
  Lp.operatorMultiplication 4 (BoundedContinuousFunction.toLpTop μStrip ℝ A)
    (continuationWindowWeight δ R)

/-- Banach smoothness for the actual displacement in a fixed weighted
column. No decay of the weight outside the window is needed. -/
theorem contDiffOn_continuationWindowColumn (δ R : ℝ) {K : V → Y} {U : Set V}
    (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K U) :
    ContDiffOn ℝ ∞ (continuationWindowColumn δ R K U hK.continuousOn) (boundedCompositionDomain U) := by
  let e := ContinuousLinearMap.smulRightL ℝ ℝ Y (ContinuousLinearMap.id ℝ ℝ)
  have he := contDiffOn_boundedOpenComposition (α := Point) hU (e.contDiff.comp_contDiffOn hK)
  have hf := (BoundedContinuousFunction.toLpTop (E := ℝ →L[ℝ] Y) μStrip ℝ).contDiff.comp_contDiffOn he
  exact ((Lp.operatorMultiplication (μ := μStrip) (E := ℝ) (F := Y) 4).contDiff.comp_contDiffOn hf).clm_apply
    contDiffOn_const

omit [NormedSpace ℝ V] in
/-- The actual pointwise column is the growing weight on the core, and
zero off the core. -/
theorem continuationWindowColumn_ae (δ R : ℝ) (K : V → Y) (U : Set V)
    (hK : ContinuousOn K U) {x : Point →ᵇ V} (hx : x ∈ boundedCompositionDomain U) :
    continuationWindowColumn δ R K U hK x =ᵐ[μStrip] fun z ↦
      ((continuationWeightWindow R).indicator (fun w : Point ↦ Real.exp (δ * |w.1|)) z) • K (x z) := by
  let e := ContinuousLinearMap.smulRightL ℝ ℝ Y (ContinuousLinearMap.id ℝ ℝ)
  let A := boundedOpenComposition (e ∘ K) U (e.continuous.comp_continuousOn hK) x
  filter_upwards [Lp.operatorMultiplication_ae (BoundedContinuousFunction.toLpTop μStrip ℝ A)
      (continuationWindowWeight δ R),
    BoundedContinuousFunction.coeFn_toLpTop μStrip (𝕜 := ℝ) A, continuationWindowWeight_ae δ R] with z h hA hw
  change Lp.operatorMultiplication 4 (BoundedContinuousFunction.toLpTop μStrip ℝ A)
    (continuationWindowWeight δ R) z = _
  rw [h, hA, hw]
  change (boundedOpenComposition (e ∘ K) U (e.continuous.comp_continuousOn hK) x z) _ = _
  rw [boundedOpenComposition_apply (e ∘ K) U (e.continuous.comp_continuousOn hK) hx]
  rfl

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

/-- The finite-dimensional parameters multiply the literal Hamiltonian
columns of a nonlinear state chart. -/
def continuationStateFamily (Ψ : X → B) (columns : Fin n → X → B)
    (z : X × (Fin n → ℝ)) : B :=
  Ψ z.1 + ∑ i, z.2 i • columns i z.1

theorem contDiffOn_continuationStateFamily {U : Set X} {Ψ : X → B} {columns : Fin n → X → B}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hcolumns : ∀ i, ContDiffOn ℝ ∞ (columns i) U) :
    ContDiffOn ℝ ∞ (continuationStateFamily Ψ columns) (U ×ˢ (univ : Set (Fin n → ℝ))) := by
  have hfst : MapsTo (Prod.fst : X × (Fin n → ℝ) → X) (U ×ˢ (univ : Set (Fin n → ℝ))) U :=
    fun _ h ↦ h.1
  apply (hΨ.comp contDiff_fst.contDiffOn hfst).add
  apply ContDiffOn.sum
  intro i _
  exact (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp
    contDiff_snd).contDiffOn).smul ((hcolumns i).comp contDiff_fst.contDiffOn hfst)

/-- At the zero perturbation the exact derivative in the state variable is
the original actual state derivative, not a new unproved chart operator. -/
theorem hasFDerivAt_continuationStateFamily_state {Ψ : X → B} {columns : Fin n → X → B}
    {L : X →L[ℝ] B} (hΨ : HasFDerivAt Ψ L 0) :
    HasFDerivAt (fun x ↦ continuationStateFamily Ψ columns (x,0)) L 0 := by
  simpa only [continuationStateFamily, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using hΨ

/-- The actual differential of the finite chart combines the unperturbed
state differential and the geometric parameter columns at zero. -/
def continuationStateFamilyLinearization (L : X →L[ℝ] B) (columns : Fin n → X → B) :
    (X × (Fin n → ℝ)) →L[ℝ] B :=
  L.comp (ContinuousLinearMap.fst ℝ X _) +
    ∑ i, (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ X _)).smulRight (columns i 0))

@[simp] theorem continuationStateFamilyLinearization_apply (L : X →L[ℝ] B)
    (columns : Fin n → X → B) (z : X × (Fin n → ℝ)) :
    continuationStateFamilyLinearization L columns z = L z.1 + ∑ i, z.2 i • columns i 0 := by
  simp [continuationStateFamilyLinearization]

/-- The simultaneous derivative, not only the two partial derivatives. -/
theorem hasFDerivAt_continuationStateFamily {Ψ : X → B} {columns : Fin n → X → B}
    {L : X →L[ℝ] B} (hΨ : HasFDerivAt Ψ L 0)
    (hc : ∀ i, DifferentiableAt ℝ (columns i) 0) :
    HasFDerivAt (continuationStateFamily Ψ columns) (continuationStateFamilyLinearization L columns) (0,0) := by
  let P := X × (Fin n → ℝ)
  let proj (i : Fin n) : P →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ X _)
  have hs : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ X (Fin n → ℝ)) ((0,0) : P) := hasFDerivAt_fst
  have hbase := hΨ.comp ((0,0) : P) hs
  have hsum : HasFDerivAt (fun z : P ↦ ∑ i, z.2 i • columns i z.1)
      (∑ i, (proj i).smulRight (columns i 0)) ((0,0) : P) := by
    apply HasFDerivAt.fun_sum
    intro i _
    have h := (proj i).hasFDerivAt (x := ((0,0) : P))
    have hi := (hc i).hasFDerivAt.comp ((0,0) : P) hs
    have hh := h.smul hi
    change HasFDerivAt (fun z : P ↦ z.2 i • columns i z.1)
      ((0 : ℝ) • ((fderiv ℝ (columns i) 0).comp (ContinuousLinearMap.fst ℝ X _)) +
        (proj i).smulRight (columns i 0)) (0,0) at hh
    simpa only [zero_smul, zero_add] using hh
  exact hbase.add hsum

omit [NormedSpace ℝ X] in
/-- At the reference state, the actual finite family is exactly the sum of
the original geometrically constructed Hamiltonian columns. -/
theorem continuationStateFamily_origin {Ψ : X → B} {columns : Fin n → X → B} (hΨ : Ψ 0 = 0)
    (a : Fin n → ℝ) :
    continuationStateFamily Ψ columns (0,a) = ∑ i, a i • columns i 0 := by
  simp only [continuationStateFamily,hΨ,zero_add]

end JainFirst.Floer
