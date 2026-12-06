module

public import JainFirst.Native.StripAnalysis.FibrePartition
public import JainFirst.Native.StripAnalysis.Sobolev
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Topology.Algebra.Module.Complement

/-! Closed graphs of the actual weighted derivative and weighted value
enable native chart transfer on smooth compact cores. No uniform first
derivative bound on the pointwise fibre identification is assumed. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped NNReal Topology
open MeasureTheory JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open scoped ENNReal

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- At one fixed completed physical chart, Fredholmness and the
injective weighted value slot suffice to control the original norm. -/
theorem exists_norm_le_derivative_value
    (D : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hD : D.IsFredholm) (hSurj : Surjective D) (hV : Injective V) :
    ∃ B > (0 : ℝ), ∀ x : X, ‖x‖ ≤ B * ‖(D x,V x)‖ := by
  let : FiniteDimensional ℝ D.ker := hD.finite_ker
  obtain ⟨Q,hQ⟩ :=
    (D.exists_rightInverse_iff_closedComplemented_ker (D.isQuotientMap hSurj)).2
      hD.closedComplemented_ker
  let J := V.comp D.ker.subtypeL
  have hJ : Injective J.toLinearMap := by
    intro x y h
    apply Subtype.ext
    apply hV
    exact h
  let L : D.ker ≃ₗ[ℝ] J.toLinearMap.range := LinearEquiv.ofInjective J.toLinearMap hJ
  let : FiniteDimensional ℝ J.toLinearMap.range :=
    FiniteDimensional.of_injective L.symm.toLinearMap L.symm.injective
  let L' := L.symm.toLinearMap.toContinuousLinearMap
  have hInv (x : D.ker) : ‖x‖ ≤ ‖L'‖ * ‖V x.val‖ := by
    have h := L'.le_opNorm (L x)
    change ‖L.symm (L x)‖ ≤ ‖L'‖ * ‖V x.val‖ at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  let B := 1 + ‖Q‖ + ‖L'‖ * (1 + ‖V‖ * ‖Q‖)
  refine ⟨B,by dsimp [B]; positivity,fun x ↦ ?_⟩
  let k : D.ker := ⟨x - Q (D x),by
    change D (x - Q (D x)) = 0
    have hx : D (Q (D x)) = D x := hQ (D x)
    rw [map_sub,hx,sub_self]⟩
  let m := ‖(D x,V x)‖
  have hmD : ‖D x‖ ≤ m := le_max_left _ _
  have hmV : ‖V x‖ ≤ m := le_max_right _ _
  have hmQ : ‖Q (D x)‖ ≤ ‖Q‖ * m :=
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hmD (norm_nonneg _))
  have hmVk : ‖V k.val‖ ≤ (1 + ‖V‖ * ‖Q‖) * m := by
    change ‖V (x - Q (D x))‖ ≤ _
    rw [map_sub]
    calc
      _ ≤ ‖V x‖ + ‖V (Q (D x))‖ := norm_sub_le _ _
      _ ≤ m + ‖V‖ * (‖Q‖ * m) := add_le_add hmV
        ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left hmQ (norm_nonneg _)))
      _ = _ := by ring
  calc
    ‖x‖ = ‖k.val + Q (D x)‖ := by
      rw [show k.val + Q (D x) = x from sub_add_cancel _ _]
    _ ≤ ‖k‖ + ‖Q (D x)‖ := norm_add_le _ _
    _ ≤ ‖L'‖ * ((1 + ‖V‖ * ‖Q‖) * m) + ‖Q‖ * m :=
      add_le_add ((hInv k).trans (mul_le_mul_of_nonneg_left hmVk (norm_nonneg L'))) hmQ
    _ ≤ B * m := by
      dsimp [B]
      nlinarith only [show 0 ≤ m from norm_nonneg _]

/-- The derivative plus value has closed range in the product of the
actual residual and value spaces, so density can be used without
discarding the original weighted trace completion. -/
theorem isClosed_range_derivative_value
    (D : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hD : D.IsFredholm) (hSurj : Surjective D) (hV : Injective V) :
    IsClosed (range (D.prod V)) := by
  have hInj : Injective (D.prod V) := fun x y h ↦ hV (congrArg Prod.snd h)
  apply (ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective _ hInj).2
  obtain ⟨B,hB,h⟩ := exists_norm_le_derivative_value D V hD hSurj hV
  let K : ℝ≥0 := ⟨B,hB.le⟩
  refine ⟨K,antilipschitzWith_iff_le_mul_dist.2 fun x y ↦ ?_⟩
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact h (x-y)

variable {X' Y' Z' : Type}
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

/-- Extend pointwise existential transport of actual smooth compact
core states in the indicated direction. The closed graph, not any
analytic guess about transported derivative slots, gives the genuine
completed state. -/
theorem exists_nativeState_of_dense_derivative_value_transport
    (D : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hD : D.IsFredholm) (hSurj : Surjective D) (hV : Injective V)
    (D' : X' →L[ℝ] Y') (V' : X' →L[ℝ] Z')
    (A : Y' →L[ℝ] Y) (B : Z' →L[ℝ] Z)
    (core : Set X') (hcore : Dense (Submodule.span ℝ core : Set X'))
    (h : ∀ x ∈ core, ∃ y : X, D y = A (D' x) ∧ V y = B (V' x))
    (x : X') : ∃ y : X, D y = A (D' x) ∧ V y = B (V' x) := by
  let F : X' →L[ℝ] Y × Z := (A.comp D').prod (B.comp V')
  have hc : IsClosed (F ⁻¹' range (D.prod V)) :=
    (isClosed_range_derivative_value D V hD hSurj hV).preimage F.continuous
  let G := (D.prod V).range.comap F.toLinearMap
  have hsub : core ⊆ G := by
    intro x hx
    obtain ⟨y,hDy,hVy⟩ := h x hx
    exact ⟨y,Prod.ext hDy hVy⟩
  have hspan : Submodule.span ℝ core ≤ G := Submodule.span_le.mpr hsub
  have hx : x ∈ F ⁻¹' range (D.prod V) :=
    (closure_minimal hspan hc) (hcore x)
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,congrArg Prod.fst hy,congrArg Prod.snd hy⟩

/-- A one-direction genuine core transport with injective value gauge
is already enough for the upper bound on the native exterior kernel.
Its destination is the original retained product chart, not an
abstract chart carrying an unrelated finite-dimensional space. -/
theorem exists_kerInjection_of_dense_derivative_value_transport
    (D : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hD : D.IsFredholm) (hSurj : Surjective D) (hV : Injective V)
    (D' : X' →L[ℝ] Y') (V' : X' →L[ℝ] Z') (hV' : Injective V')
    (A : Y' →L[ℝ] Y) (B : Z' →L[ℝ] Z) (hB : Injective B)
    (core : Set X') (hcore : Dense (Submodule.span ℝ core : Set X'))
    (h : ∀ x ∈ core, ∃ y : X, D y = A (D' x) ∧ V y = B (V' x)) :
    ∃ L : D'.ker →ₗ[ℝ] D.ker, Injective L := by
  classical
  let pick := exists_nativeState_of_dense_derivative_value_transport D V hD hSurj hV
    D' V' A B core hcore h
  let f (x : D'.ker) : D.ker := ⟨(pick x.val).choose,
    (pick x.val).choose_spec.1.trans (by rw [show D' x.val = 0 from x.property,map_zero])⟩
  have hf (x : D'.ker) : V (f x).val = B (V' x.val) := (pick x.val).choose_spec.2
  let L : D'.ker →ₗ[ℝ] D.ker :=
    { toFun := f
      map_add' := fun x y ↦ Subtype.ext (hV (by
        change V (f (x+y)).val = V ((f x).val + (f y).val)
        rw [hf,map_add,hf,hf]
        change B (V' (x.val+y.val)) = B (V' x.val) + B (V' y.val)
        rw [map_add,map_add]))
      map_smul' := fun c x ↦ Subtype.ext (hV (by
        change V (f (c • x)).val = V (c • (f x).val)
        rw [hf,map_smul,hf]
        change B (V' (c • x.val)) = c • B (V' x.val)
        rw [map_smul,map_smul])) }
  refine ⟨L,fun x y hxy ↦ Subtype.ext (hV' (hB ?_))⟩
  change f x = f y at hxy
  rw [← hf,← hf,hxy]

/-- Literal weighted zeroth-slot injectivity on the completed native
source. The norm-control and graph transfer are therefore valid on
arbitrary original Sobolev states, not only on smooth representatives. -/
theorem nativeStripWeightedValue_injective
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (δ : ℝ) (hδ : 0 ≤ δ) (P : Bool → ℝ → Submodule ℝ E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Injective (stripGrowingValueL δ P p) := by
  intro x y hxy
  apply stripSobolevValue_injective δ hδ P p
  apply Lp.ext
  filter_upwards [stripSobolevValue_ae δ hδ P p x, stripSobolevValue_ae δ hδ P p y,
    stripGrowingValueL_ae δ P p x, stripGrowingValueL_ae δ P p y]
    with z hx hy hvx hvy
  have h := congrArg (fun u : StripLp (E := E) p ↦ u z) hxy
  rw [hvx,hvy] at h
  rw [hx,hy,h]

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_kerInjection_of_dense_derivative_value_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_kerInjection_of_dense_derivative_value_transport
