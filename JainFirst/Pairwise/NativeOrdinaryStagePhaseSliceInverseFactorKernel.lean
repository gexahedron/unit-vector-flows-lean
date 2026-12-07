module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseFactorViews
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseGraphTransfer

/-! Any vector in the genuine original base exterior kernel is detected
in the single moving factor. Inactive factors are excluded by their
literal stationary operator on the unweighted completion; the moving
factor and the original exterior both retain the original weight. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal
open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Pairwise.OrdinaryStageBase

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "W" E:max => (Dart E → U₂)
local notation "Y" E:max => StripLp (E := W E) 4
local notation "Yloc" => StripLp (E := Z) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem stationaryFactor_read_zero_on_kernel
    {E : Type} [Fintype E] {δ : ℝ} (hδ : 0 ≤ δ)
    {P₀ : Bool → ℝ → Submodule ℝ (W E)} {P : Bool → ℝ → Submodule ℝ Z}
    (D₀ : StripW1p δ P₀ 4 →L[ℝ] Y E) (D : StripW1p δ P 4 →L[ℝ] Yloc)
    (Q : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z)
    (hP : P = fun side _ ↦ Q side)
    (hconst : HEq D (stripConstantPrincipal J δ (fun side _ ↦ Q side) 4))
    (hInv : (stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4).IsInvertible)
    (B : Y E →L[ℝ] Yloc)
    (core : Set (StripW1p δ P₀ 4)) (hdense : Dense (Submodule.span ℝ core : Set (StripW1p δ P₀ 4)))
    (hcore : ∀ x ∈ core, ∃ y : StripW1p δ P 4,
      D y = B (D₀ x) ∧ stripGrowingValueL δ P 4 y = B (stripGrowingValueL δ P₀ 4 x))
    (x : D₀.ker) :
    B (stripGrowingValueL δ P₀ 4 x.val) = 0 := by
  subst P
  have hD := eq_of_heq hconst
  subst D
  let A := stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4
  let : CompleteSpace (StripW1p 0 (fun side _ ↦ Q side) 4) :=
    Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ P₀ 4) := Submodule.topologicalClosure.completeSpace _
  have hFred : A.IsFredholm := by
    dsimp only [A]
    obtain ⟨e,he⟩ := hInv
    rw [← he]
    exact e.isFredholm
  have h0 : |(0 : ℝ)| ≤ δ - 0 := by simpa using hδ
  let M := stripDirectionalTarget (E := Z) δ 0 0 h0 4
  let N := stripDirectionalSource δ 0 0 h0 (fun side _ ↦ Q side) 4
  let C := M.comp B
  have hsrc : ∀ x ∈ core, ∃ y : StripW1p 0 (fun side _ ↦ Q side) 4,
      A y = C (D₀ x) ∧ stripGrowingValueL 0 (fun side _ ↦ Q side) 4 y =
        C (stripGrowingValueL δ P₀ 4 x) := by
    intro w hw
    obtain ⟨y,hyD,hyV⟩ := hcore w hw
    refine ⟨N y,?_,?_⟩
    · change stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4 (N y) = M (B (D₀ w))
      rw [zeroWeight_stationary_derivative_of_weighted δ 4 h0 Q J y, hyD]
    · change stripGrowingValueL 0 (fun side _ ↦ Q side) 4 (N y) =
        M (B (stripGrowingValueL δ P₀ 4 w))
      rw [zeroWeight_value_of_weighted δ 4 _ h0 y, hyV]
  obtain ⟨y,hyD,hyV⟩ := exists_nativeState_of_dense_derivative_value_transport
    A (stripGrowingValueL 0 (fun side _ ↦ Q side) 4) hFred hInv.bijective.2
    (nativeStripWeightedValue_injective 0 le_rfl _ 4) D₀ (stripGrowingValueL δ P₀ 4)
    C C core hdense hsrc x.val
  have hzD : A y = 0 := by rw [hyD,show D₀ x.val = 0 from x.property,map_zero]
  have hz : y = 0 := hInv.bijective.1 (hzD.trans (map_zero A).symm)
  have hRead : M (B (stripGrowingValueL δ P₀ 4 x.val)) = M 0 := by
    change C (stripGrowingValueL δ P₀ 4 x.val) = M 0
    rw [← hyV,hz,map_zero,map_zero]
  exact zeroWeight_target_injective (F := Z) δ 4 h0 hRead

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (r : V → ℝ) (hr : ∀ v, 0 < r v) {δ : ℝ} (hδ : 0 ≤ δ)
    (P : V → Bool → ℝ → Submodule ℝ Z) (P₀ : Bool → ℝ → Submodule ℝ (W E))
    (D₀ : StripW1p δ P₀ 4 →L[ℝ] Y E)
    (D : ∀ v, StripW1p δ (P v) 4 →L[ℝ] Yloc)

include hδ in
/-- Project into the true moving component, not a dimension bound
postulated by a stand-in chart. This projection is injective on the
completed retained kernel because the inactive readouts vanish and
the normalized graph's weighted state readouts jointly separate it. -/
theorem exists_originalBaseKernelInjection_to_movingFactor
    (a : V) (hFred : (D a).IsFredholm) (hOnto : Surjective (D a))
    (hInactive : ∀ v, v ≠ a → ∃ (Q : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z),
      P v = (fun side _ ↦ Q side) ∧
      HEq (D v) (stripConstantPrincipal J δ (fun side _ ↦ Q side) 4) ∧
      (stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4).IsInvertible)
    (B : Y E →L[ℝ] Y E) (hB : Injective B)
    (core : Set (StripW1p δ P₀ 4)) (hdense : Dense (Submodule.span ℝ core : Set (StripW1p δ P₀ 4)))
    (hcore : ∀ x ∈ core, ∃ y : StripW1p δ (baseStripPlanes G φ P) 4,
      baseStripNormalizedDerivative G φ r hr δ P 4 D y = B (D₀ x) ∧
      stripGrowingValueL δ (baseStripPlanes G φ P) 4 y = B (stripGrowingValueL δ P₀ 4 x)) :
    ∃ L : D₀.ker →ₗ[ℝ] (D a).ker, Injective L := by
  classical
  let N := baseStripNormalizedTarget G φ r hr 4
  let S := baseStripNormalizedSource G φ r hr δ P 4
  let V₀ := stripGrowingValueL δ P₀ 4
  let proj (v : V) : Y E →L[ℝ] Yloc :=
    (ContinuousLinearMap.proj v).comp (N.toContinuousLinearMap.comp B)
  have hproj (v : V) : ∀ x ∈ core, ∃ y : StripW1p δ (P v) 4,
      D v y = proj v (D₀ x) ∧ stripGrowingValueL δ (P v) 4 y = proj v (V₀ x) := by
    intro x hx
    obtain ⟨y,hyD,hyV⟩ := hcore x hx
    refine ⟨S y v,?_,?_⟩
    · change D v (S y v) = N (B (D₀ x)) v
      rw [← hyD,normalizedGraph_derivative_factor]
    · change stripGrowingValueL δ (P v) 4 (S y v) = N (B (V₀ x)) v
      rw [← hyV,normalizedGraph_value_factor]
  have hZero (v : V) (hv : v ≠ a) (x : D₀.ker) : proj v (V₀ x.val) = 0 := by
    obtain ⟨Q,J,hP,hC,hI⟩ := hInactive v hv
    exact stationaryFactor_read_zero_on_kernel hδ D₀ (D v) Q J hP hC hI
      (proj v) core hdense (hproj v) x
  let : CompleteSpace (StripW1p δ (P a) 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ P₀ 4) := Submodule.topologicalClosure.completeSpace _
  let Vₐ := stripGrowingValueL δ (P a) 4
  have hVa := nativeStripWeightedValue_injective δ hδ (P a) 4
  let pick := exists_nativeState_of_dense_derivative_value_transport (D a) Vₐ
    hFred hOnto hVa D₀ V₀ (proj a) (proj a) core hdense (hproj a)
  let f (x : D₀.ker) : (D a).ker := ⟨(pick x.val).choose,
    (pick x.val).choose_spec.1.trans (by rw [show D₀ x.val = 0 from x.property,map_zero])⟩
  have hf (x : D₀.ker) : Vₐ (f x).val = proj a (V₀ x.val) := (pick x.val).choose_spec.2
  let L : D₀.ker →ₗ[ℝ] (D a).ker :=
    { toFun := f
      map_add' := fun x y ↦ Subtype.ext (hVa (by
        change Vₐ (f (x+y)).val = Vₐ ((f x).val + (f y).val)
        rw [hf,map_add,hf,hf]
        change proj a (V₀ (x.val+y.val)) = proj a (V₀ x.val) + proj a (V₀ y.val)
        rw [map_add,map_add]))
      map_smul' := fun c x ↦ Subtype.ext (hVa (by
        change Vₐ (f (c • x)).val = Vₐ (c • (f x).val)
        rw [hf,map_smul,hf]
        change proj a (V₀ (c • x.val)) = c • proj a (V₀ x.val)
        rw [map_smul,map_smul])) }
  refine ⟨L,fun x y hxy ↦ Subtype.ext
    (nativeStripWeightedValue_injective δ hδ P₀ 4 (hB (N.injective ?_)))⟩
  funext v
  change proj v (V₀ x.val) = proj v (V₀ y.val)
  by_cases hv : v = a
  · subst v
    rw [← hf,← hf,show f x = f y from hxy]
  · rw [hZero v hv x,hZero v hv y]

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_originalBaseKernelInjection_to_movingFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_originalBaseKernelInjection_to_movingFactor
