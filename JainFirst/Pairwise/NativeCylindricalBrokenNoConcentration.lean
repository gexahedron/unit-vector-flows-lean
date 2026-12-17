module

public import JainFirst.Unconditional.CrossBlock.Exclusion
public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.NativeStripShiftMass

/-!
# The same selected cross-block profiles have no concentration points

Apply the original index-two exclusion to each actual shifted source
sequence.  Its full index is the one of the SAME retained physical family:
the existing energy-index theorem proves its invariance under translation.
The original positive profile cost then rules out every concentration point.
There is no separately chosen chain, regular parameter, weight or profile.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalBroken

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.StripCompactness

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 195000

variable (D : Type) [Fintype D]
local notation "Target" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "form" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance brokenConcentrationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {A : StripData (form D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)
  {input output : HamiltonianChord A L₀ L₁}

/-- Every concentration set of every supplied selected profile of the same
cross-block sequence is empty.  Its original positive cost is used, and
the all-strip regularity and energy-index inputs refer to one selection
and one original positive weight throughout. -/
theorem selected_profile_concentration_empty {δ : ℝ}
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hEnds : input ≠ output) (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : Target D → W}
    {c : ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ConfinedSelectedStripProfile e u c χ) : p.concentration = ∅ := by
  by_contra hZ
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hZ
  let v (n : ℕ) := (u n).longitudinalShift (c n)
  have hTwo' (n : ℕ) : levelIndex D j₀ j₁ hRange₀ hRange₁ selection (v n) = 2 :=
    (levelIndex_longitudinalShift D j₀ j₁ hRange₀ hRange₁ selection hEI (u n) (c n)).trans (hTwo n)
  apply not_concentrates D j₀ j₁ hRange₀ hRange₁ selection hEI hMass hReg hEnds v hTwo'
  refine ⟨z, χ, hχ, fun ρ hρ ↦ ?_⟩
  filter_upwards [p.concentration_mass z hz ρ hρ] with n hn
  change χ ≤ ∫ w in ball z ρ ∩ complexStrip, ((u n).longitudinalShift (c n)).complexDensity w
  rw [(u n).longitudinalShift_mass (c n) (isOpen_ball.measurableSet.inter isClosed_complexStrip.measurableSet)]
  exact hn

/-- The literal incoming crossings supply the distinct exterior chords;
no separate chord inequality or bubble-free-profile premise is supplied. -/
theorem crossIncoming_profile_concentration_empty {δ R : ℝ} {hR : 0 < R}
    (T : NativeCylindricalTestWindow hR)
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hCross : CrossIncomingEnds T input output) (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : Target D → W}
    {c : ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ConfinedSelectedStripProfile e u c χ) : p.concentration = ∅ :=
  selected_profile_concentration_empty D j₀ j₁ hRange₀ hRange₁ selection
    hEI hMass hReg hCross.ne u hTwo hχ p

end JainFirst.Pairwise.NativeCylindricalBroken

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.selected_profile_concentration_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.selected_profile_concentration_empty

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.crossIncoming_profile_concentration_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.crossIncoming_profile_concentration_empty
