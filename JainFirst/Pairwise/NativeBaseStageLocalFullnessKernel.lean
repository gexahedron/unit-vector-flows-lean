module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseFactorKernel

/-!
# Detecting the full base kernel in all moving factors

The comparison uses the original positive weight on the physical graph
section and on every moving factor. An inactive factor is read in its
genuine constant model at weight zero only to prove that its weighted
value vanishes. No weighted inverse for an inactive factor is assumed.

The finite family of moving factors may contain more than one member,
and may be empty. Their actual kernels jointly detect the original
completed graph kernel through the retained derivative and value
identities on the dense smooth core.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise.NativeBaseStageLocalFullness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Pairwise.OrdinaryStageBase
open JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "W" E:max => (Dart E → U₂)
local notation "Y" E:max => StripLp (E := W E) 4
local notation "Yloc" => StripLp (E := Z) 4
local instance baseKernelExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A stationary comparison kills a physical kernel readout without
changing the weight of the original physical operator. -/
private theorem stationaryFactor_read_zero_on_kernel
    {E : Type} [Fintype E] {δ : ℝ} (hδ : 0 ≤ δ)
    {P₀ : Bool → ℝ → Submodule ℝ (W E)} {P : Bool → ℝ → Submodule ℝ Z}
    (D₀ : StripW1p δ P₀ 4 →L[ℝ] Y E) (D : StripW1p δ P 4 →L[ℝ] Yloc)
    (Q : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z)
    (hP : P = fun side _ ↦ Q side)
    (hconst : HEq D (stripConstantPrincipal J δ (fun side _ ↦ Q side) 4))
    (hInv : (stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4).IsInvertible)
    (B : Y E →L[ℝ] Yloc)
    (core : Set (StripW1p δ P₀ 4))
    (hdense : Dense (Submodule.span ℝ core : Set (StripW1p δ P₀ 4)))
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
/-- All active comparison kernels together detect the actual completed
physical kernel. Inactive factors contribute zero by their constant
unweighted model; active factors retain the original positive weight.
The injection is constructed from the dense derivative/value identities,
without assuming a kernel-rank bound or a chart-index comparison. -/
theorem exists_originalBaseKernelInjection_to_activeFactors
    (active : Set V)
    (hFred : ∀ v : active, (D v.val).IsFredholm)
    (hOnto : ∀ v : active, Surjective (D v.val))
    (hInactive : ∀ v, v ∉ active → ∃ (Q : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z),
      P v = (fun side _ ↦ Q side) ∧
      HEq (D v) (stripConstantPrincipal J δ (fun side _ ↦ Q side) 4) ∧
      (stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4).IsInvertible)
    (B : Y E →L[ℝ] Y E) (hB : Injective B)
    (core : Set (StripW1p δ P₀ 4))
    (hdense : Dense (Submodule.span ℝ core : Set (StripW1p δ P₀ 4)))
    (hcore : ∀ x ∈ core, ∃ y : StripW1p δ (baseStripPlanes G φ P) 4,
      baseStripNormalizedDerivative G φ r hr δ P 4 D y = B (D₀ x) ∧
      stripGrowingValueL δ (baseStripPlanes G φ P) 4 y = B (stripGrowingValueL δ P₀ 4 x)) :
    ∃ L : D₀.ker →ₗ[ℝ] (∀ v : active, (D v.val).ker), Injective L := by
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
  have hZero (v : V) (hv : v ∉ active) (x : D₀.ker) : proj v (V₀ x.val) = 0 := by
    obtain ⟨Q,J,hP,hC,hI⟩ := hInactive v hv
    exact stationaryFactor_read_zero_on_kernel hδ D₀ (D v) Q J hP hC hI
      (proj v) core hdense (hproj v) x
  let : CompleteSpace (StripW1p δ P₀ 4) := Submodule.topologicalClosure.completeSpace _
  have hVa (v : active) : Injective (stripGrowingValueL δ (P v.val) 4) :=
    nativeStripWeightedValue_injective δ hδ (P v.val) 4
  have pick (v : active) (x : StripW1p δ P₀ 4) :
      ∃ y : StripW1p δ (P v.val) 4,
        D v.val y = proj v.val (D₀ x) ∧
        stripGrowingValueL δ (P v.val) 4 y = proj v.val (V₀ x) := by
    let : CompleteSpace (StripW1p δ (P v.val) 4) := Submodule.topologicalClosure.completeSpace _
    exact exists_nativeState_of_dense_derivative_value_transport (D v.val)
      (stripGrowingValueL δ (P v.val) 4) (hFred v) (hOnto v) (hVa v)
      D₀ V₀ (proj v.val) (proj v.val) core hdense (hproj v.val) x
  let f (x : D₀.ker) (v : active) : (D v.val).ker :=
    ⟨(pick v x.val).choose,
      (pick v x.val).choose_spec.1.trans (by rw [show D₀ x.val = 0 from x.property,map_zero])⟩
  have hf (x : D₀.ker) (v : active) :
      stripGrowingValueL δ (P v.val) 4 (f x v).val = proj v.val (V₀ x.val) :=
    (pick v x.val).choose_spec.2
  let L : D₀.ker →ₗ[ℝ] (∀ v : active, (D v.val).ker) :=
    { toFun := f
      map_add' := by
        intro x y
        funext v
        apply Subtype.ext
        apply hVa v
        change stripGrowingValueL δ (P v.val) 4 (f (x+y) v).val =
          stripGrowingValueL δ (P v.val) 4 ((f x v).val + (f y v).val)
        rw [hf,map_add,hf,hf]
        change proj v.val (V₀ (x.val+y.val)) = proj v.val (V₀ x.val) + proj v.val (V₀ y.val)
        rw [map_add,map_add]
      map_smul' := by
        intro c x
        funext v
        apply Subtype.ext
        apply hVa v
        change stripGrowingValueL δ (P v.val) 4 (f (c • x) v).val =
          stripGrowingValueL δ (P v.val) 4 (c • (f x v).val)
        rw [hf,map_smul,hf]
        change proj v.val (V₀ (c • x.val)) = c • proj v.val (V₀ x.val)
        rw [map_smul,map_smul] }
  refine ⟨L,fun x y hxy ↦ Subtype.ext
    (nativeStripWeightedValue_injective δ hδ P₀ 4 (hB (N.injective ?_)))⟩
  funext v
  change proj v (V₀ x.val) = proj v (V₀ y.val)
  by_cases hv : v ∈ active
  · have he : f x ⟨v,hv⟩ = f y ⟨v,hv⟩ := congrFun hxy ⟨v,hv⟩
    rw [← hf x ⟨v,hv⟩,← hf y ⟨v,hv⟩,he]
  · rw [hZero v hv x,hZero v hv y]

end JainFirst.Pairwise.NativeBaseStageLocalFullness

/-- info: 'JainFirst.Pairwise.NativeBaseStageLocalFullness.exists_originalBaseKernelInjection_to_activeFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageLocalFullness.exists_originalBaseKernelInjection_to_activeFactors
