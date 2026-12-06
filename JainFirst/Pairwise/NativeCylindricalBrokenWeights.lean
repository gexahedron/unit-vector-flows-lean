module

public import JainFirst.Pairwise.NativeCylindricalBrokenClasses
public import JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Unconditional.CrossBlock.Mass.EnergyConstancy
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.StripTopologyCore

/-!
# Original cross-block broken-end classes and weights

The target is the literal noncompact planar-times-sphere cylinder.  Its
actual ambient inclusion and the two given brane embeddings construct all
three retractions.  The original full-index-two physical family supplies
the source energy bound and excludes concentration in every shifted
selected profile, at the same original positive weight.

The result is the full signed integral class sum on the original selected
sequence, followed by multiplication for ANY fixed original labelled
evaluation and coefficient character.  The two-profile specialization is
the original broken-end weight identity.  No class equality, energy bound,
bubble-free-profile assumption or replacement selection is supplied.

The cross-block energy-index, profile-bubble-mass and all-strip regularity
propositions remain explicit for the same selection.  The supplied finite
profile chain retains its actual convergence, separated centers and
small complement mass.  `NativeCylindricalBrokenRetained` discharges the
generic geometric hypotheses for the literal retained paper member.
Construction of the compactified boundary and its collars is separate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalBroken

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 512

variable (D : Type) [Fintype D]
local notation "Target" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "form" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "symp" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "ambient" D:max => cobordismFixedBoundary_fullAmbientInclusion D
local notation "LinearAmbient" D:max => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

local instance brokenWeightsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/- This consumer needs only the product-metric property of the literal
ambient inclusion.  Construct it from the existing factor isometries here;
the separate cylinder first-bubble and mass-construction packages are not
dependencies of the class comparison. -/
private theorem actual_cylinder_isometry : Isometry (ambient D) := by
  have h : ⇑(cobordismFixedBoundary_fullAmbientInclusion D) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion D) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  rw [h]
  exact (isometry_id.prodMap (isometry_subtype_coe.prodMap isometry_subtype_coe)).prodMap
    (sphereProductInclusion_isometry D)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D))
  (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D))
  {L₀ L₁ : Set (Target D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (form D)}

include hRange₀ hRange₁ in
/-- Literal cylinder attachment of the compact-controlled class theorem.
The actual native ambient and brane embeddings construct the retractions;
finite full chords give the required discrete intersection. -/
theorem cylindrical_selected_polygonClass
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (symp D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (symp D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    {K : Set (Target D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁}
    {u : ℕ → Strip A input output} {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (huK : ∀ n, range (u n).map ⊆ K)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {cost : ℝ}
    (p : ∀ i, ConfinedSelectedStripProfile (ambient D) u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∀ᶠ n in atTop, (u n).polygonClass = ∑ i, (p i).strip.polygonClass := by
  have h₀ : output.val chordStart ∈ range j₀ := hRange₀.symm ▸ output.property.1
  have h₁ : output.val chordFinish ∈ range j₁ := hRange₁.symm ▸ output.property.2.1
  obtain ⟨x₀, _⟩ := h₀
  obtain ⟨x₁, _⟩ := h₁
  let : Nonempty N₀ := ⟨x₀⟩
  let : Nonempty N₁ := ⟨x₁⟩
  obtain ⟨retracts, _⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding (ambient D) j₀ j₁
  have hR : Nonempty (SquareNeighborhoodRetracts (Target D) (LinearAmbient D) L₀ L₁) := by
    rw [← hRange₀, ← hRange₁]
    exact ⟨retracts⟩
  obtain ⟨retracts'⟩ := hR
  exact selected_finite_polygonClass (actual_cylinder_isometry D)
    (ambient D).isImmersion (symp D) hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero
    (finite_inter_of_finite_chords hZero hFinite).isDiscrete retracts' hK hB huK p hOrder hSmall hZ

variable {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- For the SAME original index-two selection, derive both the needed
energy bound and the empty profile concentration sets.  The conclusion
retains every original full chord and the original selected sequence. -/
theorem crossBlock_selected_polygonClass {δ : ℝ}
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (symp D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (symp D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Target D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (huK : ∀ n, range (u n).map ⊆ K)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (p : ∀ i, ConfinedSelectedStripProfile (ambient D) u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < ε) :
    ∀ᶠ n in atTop, (u n).polygonClass = ∑ i, (p i).strip.polygonClass :=
  cylindrical_selected_polygonClass D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hC₀ hC₁ hFinite
    hK (energy_le_first_of_levelIndex_two D j₀ j₁ hRange₀ hRange₁ selection hEI u hTwo)
    huK p hOrder hSmall
    (fun i ↦ selected_profile_concentration_empty D j₀ j₁ hRange₀ hRange₁ selection
      hEI hMass hReg hEnds u hTwo hCost (p i))

/-- Every fixed original labelled evaluation and character multiplies
over the same full selected chain.  The geometric class equality above,
not an assumed class or weight law, is the input to this evaluation. -/
theorem crossBlock_selected_weight_product {δ : ℝ}
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (symp D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (symp D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Target D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (huK : ∀ n, range (u n).map ⊆ K)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (p : ∀ i, ConfinedSelectedStripProfile (ambient D) u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < ε)
    {Z C : Type} [AddCommGroup Z] [Module ℤ Z] [CommMonoid C]
    (eval : PolygonClass (TopCat.of (Target D)) (stripLabels L₀ L₁) →ₗ[ℤ] Z)
    (character : Multiplicative Z →* C) :
    ∀ᶠ n in atTop, character (Multiplicative.ofAdd (eval (u n).polygonClass)) =
      ∏ i, character (Multiplicative.ofAdd (eval (p i).strip.polygonClass)) := by
  filter_upwards [crossBlock_selected_polygonClass D j₀ j₁ hRange₀ hRange₁ selection
    hZero hL₀ hL₁ hC₀ hC₁ hFinite hEI hMass hReg hK hEnds u hTwo huK hCost p hOrder hSmall]
    with n hn
  rw [hn, map_sum, ofAdd_sum, map_prod]

/-- The two original native quotient weights multiply at every supplied
two-level cross-incoming breaking of the SAME retained index-two family.
Both factors are the literal quotient points of the selected profiles. -/
theorem crossIncoming_two_level_quotient_weight {δ R : ℝ} {hR : 0 < R}
    (T : NativeCylindricalTestWindow hR)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (symp D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (symp D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Target D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁} (hCross : CrossIncomingEnds T input output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (huK : ∀ n, range (u n).map ⊆ K)
    {c : Fin 2 → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (p : ∀ i, ConfinedSelectedStripProfile (ambient D) u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < ε)
    {Z C : Type} [AddCommGroup Z] [Module ℤ Z] [CommMonoid C]
    (eval : PolygonClass (TopCat.of (Target D)) (stripLabels L₀ L₁) →ₗ[ℤ] Z)
    (character : Multiplicative Z →* C) :
    ∃ (hn : ∀ n, (u n).Nonstationary) (hp : ∀ i, (p i).strip.Nonstationary),
      ∀ᶠ n in atTop,
        character (Multiplicative.ofAdd (eval (NativeInterface.V2.stripPoint A input output ⟨u n, hn n⟩).polygonClass)) =
          character (Multiplicative.ofAdd
            (eval (NativeInterface.V2.stripPoint A (p 0).input (p 0).output ⟨(p 0).strip, hp 0⟩).polygonClass)) *
          character (Multiplicative.ofAdd
            (eval (NativeInterface.V2.stripPoint A (p 1).input (p 1).output ⟨(p 1).strip, hp 1⟩).polygonClass)) := by
  have hn (n : ℕ) : (u n).Nonstationary :=
    NativeInterface.V2.nonstationary_of_distinct_chords (u n) hCross.ne
  have hz (i : Fin 2) : (p i).concentration = ∅ :=
    selected_profile_concentration_empty D j₀ j₁ hRange₀ hRange₁ selection
      hEI hMass hReg hCross.ne u hTwo hCost (p i)
  have hp (i : Fin 2) : (p i).strip.Nonstationary := (p i).essential.resolve_left (by simp [hz i])
  refine ⟨hn, hp, ?_⟩
  have hw : ∀ᶠ n in atTop,
      character (Multiplicative.ofAdd (eval (u n).polygonClass)) =
        ∏ i : Fin 2, character (Multiplicative.ofAdd (eval (p i).strip.polygonClass)) :=
    crossBlock_selected_weight_product (N := 1) D j₀ j₁ hRange₀ hRange₁ selection
    hZero hL₀ hL₁ hC₀ hC₁ hFinite hEI hMass hReg hK hCross.ne u hTwo huK
    hCost p hOrder hSmall eval character
  simpa only [NativeInterface.V2.stripPoint, StripModuli.polygonClass_mk,
    Fin.prod_univ_two] using hw

end JainFirst.Pairwise.NativeCylindricalBroken

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.cylindrical_selected_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.cylindrical_selected_polygonClass

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.crossBlock_selected_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.crossBlock_selected_polygonClass

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.crossBlock_selected_weight_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.crossBlock_selected_weight_product

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.crossIncoming_two_level_quotient_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.crossIncoming_two_level_quotient_weight
