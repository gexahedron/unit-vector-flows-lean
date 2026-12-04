module

public import JainFirst.Unconditional.CrossBlock.TotalIndex
public import JainFirst.Unconditional.CrossBlock.CrossIncoming

/-!
# No bubble in a cross-block index-two degeneration

Blueprint node `cross-block-bubbles` (manuscript §3.1: "Thus this compactification has only broken-strip boundary
points"). A disc or sphere bubble of a sequence of strips, at a boundary point or at an interior point, arises from
concentration of the original energy density at one source point (`Concentrates`). For one retained matched chain
the two bounds of `TotalIndex.lean` contradict each other:

* **`not_concentrates`**: on the fixed cylinder, with the energy–index identity, the `+2π` mass budget and
  regularity of all actual strips at one positive weight of the window, the energy of a sequence of actual
  full-index-two strips joining two distinct exterior chords does not concentrate at any source point.
* **`not_concentrates_of_crossIncoming`**: the same for exterior chords over the two literal incoming crossings of
  the selected test window.

The three hypotheses `RelativeChainEnergyIndex`, `ProfileBubbleMass` and `AllStripsRegular` are the conclusions of
the open actions `cross-block-bubbles--relative-chain-energy-index`, `cross-block-bubbles--profile-bubble-mass` and
`cylindrical-test-curves--all-strip-regularity`, for one given selection of the section families. These theorems
are implications from them. "Full index two" means `levelIndex = 2` for that selection.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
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

local instance crossBlockExclusionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {input output : HamiltonianChord A L₀ L₁}

/-- **No concentration between distinct exterior chords.** For a sequence of actual full-index-two strips with
fixed distinct exterior chords, concentration of the energy at a source point is impossible: the retained chain it
produces would have total full index both nonpositive and positive. -/
theorem not_concentrates {δ : ℝ}
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hEnds : input ≠ output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) : ¬ Concentrates D u := by
  intro hConc
  obtain ⟨c, -, hNonpos⟩ := exists_chain_index_nonpos_of_concentration D j₀ j₁ hRange₀ hRange₁ selection
    hEI hMass u hTwo hConc
  exact absurd (chainIndex_pos D j₀ j₁ hRange₀ hRange₁ selection hReg hEnds c) (not_lt.mpr hNonpos)

/-- **Exclude bubbles in cross-block strips.** The same for exterior chords over the two literal incoming crossing
points of the selected test window: in a full-index-two cross-block sequence the energy does not concentrate at any
source point, so no nonconstant disc or sphere bubble forms, on the boundary or in the interior. -/
theorem not_concentrates_of_crossIncoming {δ R : ℝ} {hR : 0 < R} (T : NativeCylindricalTestWindow hR)
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hCross : CrossIncomingEnds T input output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) : ¬ Concentrates D u :=
  not_concentrates D j₀ j₁ hRange₀ hRange₁ selection hEI hMass hReg hCross.ne u hTwo

end JainFirst.Unconditional.CrossBlock
