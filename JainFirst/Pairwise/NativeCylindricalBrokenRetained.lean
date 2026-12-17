module

public import JainFirst.Pairwise.NativeCylindricalBrokenWeights
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords

/-!
# Broken weights of the original retained cylindrical member

Attach the compact-controlled class theorem to the literal two-parameter
member `retainedData hQ W p s b`.  The existing construction supplies zero
Hamiltonian, the original lower and upper Lagrangian embeddings, closed
supports, finite complete chords, and one compact image window for every
strip.  None of these geometric conclusions is supplied as a new premise.

The exact native section selection, its original positive weight and its
three cross-block analytic propositions remain explicit.  The selected
profiles, their centers and their complement mass estimates are retained.
Construction of a compactified boundary and its collars is a separate task.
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

/-- The preselected planar rectangle times all original compact sphere
factors, inside the unchanged noncompact cylindrical target. -/
def nativeCompactWindow (D : Type) [Fintype D] {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    Set (CobordismFixedBoundaryAmbient (D → UnitSphere)) :=
  ((NativeCylindricalAdmissible.commonWindow W).prod
    (univ : Set (UnitSphere × UnitSphere))).prod univ

theorem isCompact_nativeCompactWindow (D : Type) [Fintype D] {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) : IsCompact (nativeCompactWindow D W) :=
  ((NativeCylindricalAdmissible.isCompact_commonWindow W).prod isCompact_univ).prod
    isCompact_univ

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
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance retainedBrokenExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The same compact set contains every actual incoming strip of the
retained member, including strips between the two incoming components. -/
theorem retained_incoming_range_subset
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) :
    range u.map ⊆ nativeCompactWindow RD WB := by
  rintro _ ⟨q, rfl⟩
  exact ⟨⟨NativeCylindricalAlignedAdmissible.ActualFamily.incoming_strip_mem_commonWindow
    (retainedFamily hQ W p s) b _ _ u q, mem_univ _⟩, mem_univ _⟩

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

/-- The original selected sequence has the sum of its original limiting
classes.  Actual retained-member geometry discharges all confinement,
closed-label, Lagrangian and finite-chord hypotheses of the general theorem. -/
theorem retained_crossIncoming_polygonClass {δ : ℝ} (he : edge ∉ s)
    (hEI : RelativeChainEnergyIndex RD j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass RD j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (hCross : CrossIncomingEnds WB input output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (profiles : ∀ i, ConfinedSelectedStripProfile ambient u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : ℝ,
      (∀ i, T ≤ |x - c i n|) → (u n).longitudinalWindowMass x 2 < ε) :
    ∀ᶠ n in atTop, (u n).polygonClass = ∑ i, (profiles i).strip.polygonClass := by
  have hC₀ : IsClosed L₀ :=
    Eq.mp (congrArg IsClosed hRange₀)
      (lowerEmbedding_isProperMap G φ edge P hprofile).isClosedMap.isClosed_range
  have hC₁ : IsClosed L₁ :=
    Eq.mp (congrArg IsClosed hRange₁)
      (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  exact crossBlock_selected_polygonClass RD j₀ j₁ hRange₀ hRange₁ selection
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P hprofile)
    (upperEmbedding_isLagrangian edge hR s) hC₀ hC₁
    (retainedData_incoming_chords_finite hQ W s p b he) hEI hMass hReg
    (isCompact_nativeCompactWindow RD WB) hCross.ne u hTwo
    (fun n ↦ retained_incoming_range_subset hQ W s p b (u n))
    hCost profiles hOrder hSmall

/-- The two factors are the literal unparametrized selected profiles of
the SAME retained cylindrical equation, evaluated by the same labelled
class map and character.  Confinement, label geometry and finite full
chords are derived from the retained construction. -/
theorem retained_crossIncoming_two_level_weight {δ : ℝ} (he : edge ∉ s)
    (hEI : RelativeChainEnergyIndex RD j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass RD j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (hCross : CrossIncomingEnds WB input output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    {c : Fin 2 → ℕ → ℝ} {cost : ℝ} (hCost : 0 < cost)
    (profiles : ∀ i, ConfinedSelectedStripProfile ambient u (c i) cost)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : ℝ,
      (∀ i, T ≤ |x - c i n|) → (u n).longitudinalWindowMass x 2 < ε)
    {Z C : Type} [AddCommGroup Z] [Module ℤ Z] [CommMonoid C]
    (eval : PolygonClass (TopCat.of Target) (stripLabels L₀ L₁) →ₗ[ℤ] Z)
    (character : Multiplicative Z →* C) :
    ∃ (hn : ∀ n, (u n).Nonstationary)
      (hp : ∀ i, (profiles i).strip.Nonstationary), ∀ᶠ n in atTop,
      character (Multiplicative.ofAdd (eval (NativeInterface.V2.stripPoint A input output ⟨u n, hn n⟩).polygonClass)) =
        character (Multiplicative.ofAdd (eval (NativeInterface.V2.stripPoint A (profiles 0).input
          (profiles 0).output ⟨(profiles 0).strip, hp 0⟩).polygonClass)) *
        character (Multiplicative.ofAdd (eval (NativeInterface.V2.stripPoint A (profiles 1).input
          (profiles 1).output ⟨(profiles 1).strip, hp 1⟩).polygonClass)) := by
  have hC₀ : IsClosed L₀ :=
    Eq.mp (congrArg IsClosed hRange₀)
      (lowerEmbedding_isProperMap G φ edge P hprofile).isClosedMap.isClosed_range
  have hC₁ : IsClosed L₁ :=
    Eq.mp (congrArg IsClosed hRange₁)
      (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  exact crossIncoming_two_level_quotient_weight RD j₀ j₁ hRange₀ hRange₁ selection WB
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P hprofile)
    (upperEmbedding_isLagrangian edge hR s) hC₀ hC₁
    (retainedData_incoming_chords_finite hQ W s p b he) hEI hMass hReg
    (isCompact_nativeCompactWindow RD WB) hCross u hTwo
    (fun n ↦ retained_incoming_range_subset hQ W s p b (u n))
    hCost profiles hOrder hSmall eval character

end JainFirst.Pairwise.NativeCylindricalBroken

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_polygonClass

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_two_level_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_two_level_weight
