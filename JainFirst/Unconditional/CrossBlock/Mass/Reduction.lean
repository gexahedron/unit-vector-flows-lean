module

public import JainFirst.Unconditional.CrossBlock.Mass.EnergyConstancy
public import JainFirst.Unconditional.CrossBlock.Mass.Budget

/-!
# Reduction of the profile-and-bubble mass budget to the two compactness statements

Action `cross-block-bubbles--profile-bubble-mass` on the fixed cylinder. This file assembles the proved parts:

* energy constancy along the sequence (`energy_eq_first_of_levelIndex_two`, from the energy–index identity);
* the one-sided budget of a retained chain against a local concentration cost (`energy_add_cost_le`);
* the local cost `2π` at a concentration point from a local first bubble and the bubble cost
  (`localCost_two_pi_of_concentration`, the cylindrical form of `trine_concentration_eventually_local_mass`).

It does **not** prove the two compactness statements on the noncompact cylinder, which are stated here as
propositions, for a compact region `K` of the target containing all the strips (the common window), and enter as
hypotheses:

* `CylindricalLocalBubble K`: concentration of a confined bounded sequence at a source point produces, on every
  measurable neighbourhood whose mass is eventually at most `C`, a nonconstant first component of area at most `C`
  (a sphere for the structure frozen at the time of the point, or at a boundary point a disc on the corresponding
  label for the structure frozen at that boundary time). On a compact target this is
  `exists_physicalFirstBubble_of_boundary_concentration` with `PhysicalFirstBubbleWitness.full_mass`, and
  `exists_trine_sphere_of_interior_concentration_local_mass` at interior points.
* `CylindricalChainExtraction K`: every confined bounded sequence has a subsequence with a retained chain of actual
  native limit profiles (`RetainedProfileChain`). On a compact target this is `exists_nativeStrip_selected_profiles`
  with the neck matching of `hamiltonianStrip_neck_chords_match_of_local_mass`.

No regularity, no index sign and no energy bound other than the one derived from the energy–index identity is used.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CrossBlock

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace StripCompactness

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

local instance crossBlockMassReductionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Datum

variable {L₀ L₁ : Set (Xₘ D)} (A : StripData (nativeForm D))

/-- **The bubble cost** for the frozen structures of the datum `A`: nonconstant spheres (any frozen time) and
nonconstant discs on the lower label (time `0`) and on the upper label (time `1`) have area at least `2π`. This is
a conclusion to be derived (for the literal product, from the factor monotonicity, see `BubbleCost*.lean`), never a
hypothesis of the action. -/
def FrozenBubbleCost (L₀ L₁ : Set (Xₘ D)) : Prop :=
  (∀ (t : ℝ) (s : HolomorphicSphere (A.complexStructure.freezeSmooth t)),
      (∃ x y, s.val x ≠ s.val y) → 2 * Real.pi ≤ s.area (nativeForm D)) ∧
    (∀ d : HolomorphicDisc (Iₘ D) L₀ (A.complexStructure.freezeSmooth 0), d.val.Nonconstant →
      2 * Real.pi ≤ d.val.area (nativeForm D)) ∧
    (∀ d : HolomorphicDisc (Iₘ D) L₁ (A.complexStructure.freezeSmooth 1), d.val.Nonconstant →
      2 * Real.pi ≤ d.val.area (nativeForm D))

/-- **Missing compactness statement 1 (local first bubble) on the noncompact cylinder**, for a compact region `K`
of the target (the common window). For a sequence of actual
strips with bounded energy and images in `K`, concentrating at `z`, and a measurable neighbourhood `U` of `z` whose
original mass is eventually at most `C`, there is a nonconstant first component of area at most `C`: a sphere for the
structure frozen at the time `z.im`, or (at a boundary point) a disc on the corresponding label for the structure
frozen at that boundary time. -/
def CylindricalLocalBubble (L₀ L₁ : Set (Xₘ D)) (K : Set (Xₘ D)) : Prop :=
  IsCompact K → ∀ {input output : HamiltonianChord A L₀ L₁} (v : ℕ → Strip A input output) {B : ℝ},
    (∀ n, (v n).energy ≤ B) → (∀ n, range (v n).map ⊆ K) →
    ∀ {z : ℂ} {χ : ℝ}, 0 < χ →
    (∀ r > (0 : ℝ), ∀ᶠ n in atTop, χ ≤ ∫ w in ball z r ∩ complexStrip, (v n).complexDensity w) →
    ∀ {U : Set ℂ}, MeasurableSet U → U ∈ 𝓝 z → ∀ {C : ℝ},
    (∀ᶠ n in atTop, ∫ w in U, (v n).complexDensity w ≤ C) →
    (∃ s : HolomorphicSphere (A.complexStructure.freezeSmooth z.im),
        (∃ x y, s.val x ≠ s.val y) ∧ s.area (nativeForm D) ≤ C) ∨
      (z.im = 0 ∧ ∃ d : HolomorphicDisc (Iₘ D) L₀ (A.complexStructure.freezeSmooth 0),
        d.val.Nonconstant ∧ d.val.area (nativeForm D) ≤ C) ∨
      (z.im = 1 ∧ ∃ d : HolomorphicDisc (Iₘ D) L₁ (A.complexStructure.freezeSmooth 1),
        d.val.Nonconstant ∧ d.val.area (nativeForm D) ≤ C)

/-- **Missing compactness statement 2 (retained chain) on the noncompact cylinder**, for a compact region `K` of
the target (the common window). Every sequence of actual strips
with bounded energy and images in `K` has a subsequence carrying a retained chain of actual native limit profiles,
with complete matched chords and the original exterior chords. A proof will also use that the labels are closed
embedded Lagrangians and that the chords of the datum are finite and transverse; these are properties of the fixed
datum `A` and its labels, not of the sequence. -/
def CylindricalChainExtraction (L₀ L₁ : Set (Xₘ D)) (K : Set (Xₘ D)) : Prop :=
  IsCompact K → ∀ {input output : HamiltonianChord A L₀ L₁} (v : ℕ → Strip A input output) {B : ℝ},
    (∀ n, (v n).energy ≤ B) → (∀ n, range (v n).map ⊆ K) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Nonempty (RetainedProfileChain (fun n ↦ v (ψ n)))

variable {A}

/-- **The local cost `2π` at a concentration point** (cylindrical form of `trine_concentration_eventually_local_mass`):
every fixed ball about a concentration point eventually carries more than any number below `2π`. -/
theorem localCost_two_pi_of_concentration {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hBubble : CylindricalLocalBubble D A L₀ L₁ K) (hCost : FrozenBubbleCost D A L₀ L₁)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output) {B : ℝ}
    (hB : ∀ n, (u n).energy ≤ B) (hK : ∀ n, range (u n).map ⊆ K) {z : ℂ} {χ : ℝ} (hχ : 0 < χ)
    (hm : ∀ r > (0 : ℝ), ∀ᶠ n in atTop, χ ≤ ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w) :
    ∀ r > (0 : ℝ), ∀ C < 2 * Real.pi, ∀ᶠ n in atTop,
      C < ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w := by
  intro r hr C hC
  by_contra hbad
  obtain ⟨σ, hσ, hle⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
  have hU : ∀ᶠ n in atTop, ∫ w in ball z r, (u (σ n)).complexDensity w ≤ C :=
    Eventually.of_forall fun n ↦ by
      rw [native_mass_inter_strip _ measurableSet_ball]
      exact le_of_not_gt (hle n)
  obtain hS | ⟨_, d, hd, hdA⟩ | ⟨_, d, hd, hdA⟩ :=
    hBubble hCompact (fun n ↦ u (σ n)) (fun n ↦ hB (σ n)) (fun n ↦ hK (σ n)) hχ
      (fun ρ hρ ↦ hσ.tendsto_atTop.eventually (hm ρ hρ)) measurableSet_ball (ball_mem_nhds z hr) hU
  · obtain ⟨s, hs, hsA⟩ := hS
    exact hC.not_ge ((hCost.1 _ s hs).trans hsA)
  · exact hC.not_ge ((hCost.2.1 d hd).trans hdA)
  · exact hC.not_ge ((hCost.2.2 d hd).trans hdA)

end Datum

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

/-- **The retained chain and its budget (strong form, conditional on the two compactness statements).** A
fixed-ended sequence of actual full-index-two strips concentrating at a source point has a subsequence carrying a
retained chain of actual native limit profiles (complete matched chords, the original exterior chords) whose total
energy plus `2π` is at most the energy of the first strip. -/
theorem exists_retained_chain_two_pi_of_concentrates
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hBubble : CylindricalLocalBubble D A L₀ L₁ K) (hChain : CylindricalChainExtraction D A L₀ L₁ K)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) (hConc : Concentrates D u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy := by
  have hB := energy_le_first_of_levelIndex_two D j₀ j₁ hRange₀ hRange₁ selection hEI u hTwo
  obtain ⟨z, χ, hχ, hm⟩ := hConc
  have hLocal := localCost_two_pi_of_concentration D hCompact hBubble hCost u hB (fun n ↦ hWindow (u n)) hχ hm
  obtain ⟨ψ, hψ, ⟨c⟩⟩ := hChain hCompact u hB fun n ↦ hWindow (u n)
  exact ⟨ψ, hψ, c, c.energy_add_cost_le (localCost_comp hLocal hψ.tendsto_atTop) fun n ↦ hB (ψ n)⟩

/-- `ProfileBubbleMass`, as a corollary of the strong retained form (conditional on the two compactness
statements). -/
theorem profileBubbleMass_of_compactness
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hBubble : CylindricalLocalBubble D A L₀ L₁ K) (hChain : CylindricalChainExtraction D A L₀ L₁ K) :
    ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection := by
  intro input output u hTwo hConc
  obtain ⟨ψ, -, c, hc⟩ := exists_retained_chain_two_pi_of_concentrates D j₀ j₁ hRange₀ hRange₁ selection
    hEI hCompact hWindow hCost hBubble hChain u hTwo hConc
  exact ⟨c.toMatchedChain, hc⟩

end JainFirst.Unconditional.CrossBlock
