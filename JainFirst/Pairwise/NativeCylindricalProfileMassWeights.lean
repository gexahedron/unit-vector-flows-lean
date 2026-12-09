module

public import JainFirst.Pairwise.NativeCylindricalProfileMass
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained

/-!
# Original broken-end coefficients with the physical mass premise discharged

The retained cylindrical geometry and the same selection's relative
energy-index identity now construct the physical profile/bubble budget.
Apply this construction to the original integral edge exponents and the
original inverse-circulation quotient weights.  Every supplied profile,
full chord, original datum, selected operator and positive weight is kept.

Only the same-selection relative energy-index identity and regularity,
and the actual profile convergence, order and complement-mass conditions
remain inputs.  The compactified boundary and collar coverage are separate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalBroken

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option Elab.async false
set_option maxErrors 100
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a (∅, false)
local notation "A" => retainedData hQ W p s b
local notation "L₀" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.incomingProfile WB)
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "hprofile" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (-(NativeCylindricalTestWindow.C WB) - 2)
local notation "j₀" => lowerEmbedding G φ edge P hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hRange₀" => lowerEmbedding_range G φ edge P hprofile
local notation "hRange₁" => upperEmbedding_range edge hR s
local notation "ambient" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "moved" => chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E))
local notation "movedHomotopy" => chordTimeOneHomotopic P (sphereProductForm_isSymplectic (Dart E))
local notation "originalExponent" => Characters.movingExponent G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)
local notation "originalWeight" => Characters.movingWeight G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance retainedMassWeightExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
    (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (-(NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W)) - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (-(NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W)) - 2)))
    (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)

/-- Every original integer edge exponent is conserved on the original
selected sequence, with the original inverse sign and one fixed common
normalization on the lower cylinder and the complete upper trace. -/
theorem retained_crossIncoming_original_exponents_of_energyIndex {δ : ℝ} (he : edge ∉ s)
    (hEI : RelativeChainEnergyIndex RD j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (hCross : CrossIncomingEnds WB input output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (profiles : ∀ i, ConfinedSelectedStripProfile ambient u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : ℝ,
      (∀ i, T ≤ |x - c i n|) → (u n).longitudinalWindowMass x 2 < ε) :
    ∀ᶠ n in atTop, originalExponent (u n).polygonClass =
      ∑ i, originalExponent (profiles i).strip.polygonClass :=
  retained_crossIncoming_original_exponents hQ W s p b selection he hEI
    (NativeCylindricalProfileMass.retainedData_incoming_profileBubbleMass
      hQ W s p b selection he hEI)
    hReg hCross u hTwo hCost profiles hOrder hSmall

/-- The literal original quotient weights multiply for the supplied two
selected profiles of the retained cross-incoming equation. The original
circulation f is unchanged, and there is no abstract evaluation argument. -/
theorem retained_crossIncoming_original_weights_of_energyIndex {δ : ℝ} (he : edge ∉ s)
    (hEI : RelativeChainEnergyIndex RD j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (hCross : CrossIncomingEnds WB input output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    {c : Fin 2 → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (profiles : ∀ i, ConfinedSelectedStripProfile ambient u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : ℝ,
      (∀ i, T ≤ |x - c i n|) → (u n).longitudinalWindowMass x 2 < ε)
    {K : Type} [Field K] (f : E → Kˣ) :
    ∃ (hn : ∀ n, (u n).Nonstationary)
      (hp : ∀ i, (profiles i).strip.Nonstationary), ∀ᶠ n in atTop,
      originalWeight f (NativeInterface.V2.stripPoint A input output ⟨u n, hn n⟩).polygonClass =
        originalWeight f (NativeInterface.V2.stripPoint A (profiles 0).input (profiles 0).output
          ⟨(profiles 0).strip, hp 0⟩).polygonClass *
        originalWeight f (NativeInterface.V2.stripPoint A (profiles 1).input (profiles 1).output
          ⟨(profiles 1).strip, hp 1⟩).polygonClass :=
  retained_crossIncoming_original_weights hQ W s p b selection he hEI
    (NativeCylindricalProfileMass.retainedData_incoming_profileBubbleMass
      hQ W s p b selection he hEI)
    hReg hCross u hTwo hCost profiles hOrder hSmall f

end JainFirst.Pairwise.NativeCylindricalBroken
