module

public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex
public import JainFirst.StripBubbleAccounting
public import JainFirst.Unconditional.CrossBlock.MatchedChain

/-!
# The cross-block bubble exclusion on the fixed cylinder: objects and inputs

Manuscript §3.1, verification of `D² = 0` for a cross-block entry; blueprint node `cross-block-bubbles` and its five
actions.

Everything is stated for one zero-Hamiltonian datum `A` on the fixed cylindrical ambient, two embedded boundary
supports and one carrier-wide selection of the original physical section family of every actual strip
(`MixedStageCobordismRelativeUniformFamilySelection`, produced by
`exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc`).

* `levelIndex`: the Fredholm index of the selected zero-weight physical derivative of an actual strip. By the
  selection's certificate it is the index of the selected weighted derivative at every weight of the window.
* `chainIndex`: the total over the levels of a `MatchedChain`.
* `LevelRegular δ u`: the selected weighted derivative of `u` at the weight `δ` is onto.
* `Concentrates u`: a sequence of actual strips has positive original-density mass in every small ball at one
  source point of the closed strip, on the boundary or in the interior. This is the trigger of every first bubble,
  a disc or a sphere at a boundary point or a sphere at an interior point.

The three geometric inputs of the node are stated as propositions about these same objects:

* `RelativeChainEnergyIndex` — conclusion of the action `cross-block-bubbles--relative-chain-energy-index`;
* `ProfileBubbleMass` — conclusion of the action `cross-block-bubbles--profile-bubble-mass`;
* `AllStripsRegular δ` — conclusion of `cylindrical-test-curves--all-strip-regularity` at one positive weight `δ`
  of the window.

None of them is proved in this file.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Filter Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance crossBlockInterfaceExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "planes[" j₀ "," j₁ "," m "," fr "," h₀ "," h₁ "]" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ m fr h₀ h₁

include hRange₀ in
/-- The lower side of an actual strip lies in the range of the lower embedding. -/
theorem lower_mem_range {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (s : ChordInterval) : u.map (s, chordStart) ∈ range j₀ :=
  mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hRange₀ (u.atLower s)

include hRange₁ in
/-- The upper side of an actual strip lies in the range of the upper embedding. -/
theorem upper_mem_range {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (s : ChordInterval) : u.map (s, chordFinish) ∈ range j₁ :=
  mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hRange₁ (u.atUpper s)

/-- The selected original section family of an actual strip. -/
def family {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) :
    MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) r η :=
  selection u

/-- **The full Fredholm index of an actual strip**: the index of the selected zero-weight physical derivative. -/
def levelIndex {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) : ℤ :=
  (family D j₀ j₁ hRange₀ hRange₁ selection u).reference.linearization.index

/-- The total full index of the levels of a matched chain. -/
def chainIndex {input output : HamiltonianChord A L₀ L₁} (c : MatchedChain A L₀ L₁ input output) : ℤ :=
  ∑ i, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (c.level i)

/-- **Regularity of one actual strip at the weight `δ`**: some selected weighted section of the strip, with the
certificate of the selection (same frame, tube, symbol and index as the reference), has an onto derivative. -/
def LevelRegular (δ : ℝ) {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) : Prop :=
  ∃ C : CobordismFixedBoundarySpatialSectionData A (family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      planes[j₀,j₁,u.map,(family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame,
        lower_mem_range D j₀ hRange₀ u,upper_mem_range D j₁ hRange₁ u],
    MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
      (family D j₀ j₁ hRange₀ hRange₁ selection u).reference C ∧
    Function.Surjective C.linearization

/-- **Conclusion of `cross-block-bubbles--relative-chain-energy-index`.** For every actual strip and every matched
chain with the same two exterior chords, the energy of the strip minus the total energy of the chain is `π` times
the difference of the full indices. -/
def RelativeChainEnergyIndex : Prop :=
  ∀ {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output),
    u.energy - c.energy = Real.pi *
      ((levelIndex D j₀ j₁ hRange₀ hRange₁ selection u - chainIndex D j₀ j₁ hRange₀ hRange₁ selection c : ℤ) : ℝ)

/-- **Energy concentration at a source point**: positive original-density mass of a sequence of actual strips in
every small ball at one point of the closed strip (boundary and interior points alike; a point outside the closed
strip cannot occur, its small balls do not meet the strip). -/
def Concentrates {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output) : Prop :=
  ∃ z : ℂ, ∃ χ > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ᶠ n in atTop,
    χ ≤ ∫ w in Metric.ball z ρ ∩ StripCompactness.complexStrip, (u n).complexDensity w

/-- **Conclusion of `cross-block-bubbles--profile-bubble-mass`** (the part consumed downstream). A sequence of
actual full-index-two strips with fixed exterior chords whose energy concentrates at a source point has a matched
chain with the same exterior chords whose total energy plus `2π` is at most the energy of the first strip of the
sequence. The action itself produces this chain as the retained native limit profiles of one subsequence and the
`2π` as the cost of the first bubble; neither regularity nor any index sign may enter its proof. -/
def ProfileBubbleMass : Prop :=
  ∀ {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output),
    (∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) → Concentrates D u →
    ∃ c : MatchedChain A L₀ L₁ input output, c.energy + 2 * Real.pi ≤ (u 0).energy

/-- **Conclusion of `cylindrical-test-curves--all-strip-regularity` at one positive weight `δ` of the window**:
every actual strip of the datum is regular at that weight. -/
def AllStripsRegular (δ : ℝ) : Prop :=
  0 < δ ∧ δ < η ∧ ∀ {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output),
    LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u

end JainFirst.Unconditional.CrossBlock
