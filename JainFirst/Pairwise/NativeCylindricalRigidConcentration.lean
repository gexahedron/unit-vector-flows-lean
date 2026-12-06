module

public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
public import JainFirst.Unconditional.CrossBlock.TotalIndex

/-!
# No concentration for the original cylindrical index-one strips

The retained-chain mass argument is independent of the value two of the
source index.  We apply its actual local bubble and disjoint-footprint
theorems at a fixed index below two.  Every regular profile has nonnegative
full index, whereas a bubble would force the retained chain to have
negative full index.  This proves the index-one no-bubble input needed for
the complete rigid cylindrical quotient, including after arbitrary
longitudinal shifts and subsequences.

The relative energy-index identity and regularity remain explicit inputs
of their own blueprint actions.  No index-one compactness, mass identity,
class conservation, or finiteness of the strip carrier is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 JainFirst.Pairwise.GraphTrace StripCompactness
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance rigidConcentrationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "m[" u "]" => levelIndex D j₀ j₁ hRange₀ hRange₁ selection u
local notation "Σm[" c "]" => chainIndex D j₀ j₁ hRange₀ hRange₁ selection c

/-- Equal original full indices give one physical energy for the entire
fixed-ended sequence, without imposing an energy cutoff. -/
theorem energy_eq_first_of_constant_index
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    {k : ℤ} (hIndex : ∀ n, m[u n] = k) (n : ℕ) :
    (u n).energy = (u 0).energy :=
  energy_eq_of_levelIndex_eq D j₀ j₁ hRange₀ hRange₁ selection hEI (u n) (u 0)
    ((hIndex n).trans (hIndex 0).symm)

/-- The actual local bubble and separated profile footprints yield the
same `2π` budget for every fixed source index.  The profile chain is
extracted from the original sequence; its mass bound is a conclusion. -/
theorem exists_retained_chain_bubble_budget_of_constant_index
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hBubble : CylindricalLocalBubble D A L₀ L₁ K)
    (hChain : CylindricalChainExtraction D A L₀ L₁ K)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    {k : ℤ} (hIndex : ∀ n, m[u n] = k) (hConc : Concentrates D u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy := by
  have hB (n : ℕ) : (u n).energy ≤ (u 0).energy :=
    (energy_eq_first_of_constant_index D j₀ j₁ hRange₀ hRange₁ selection hEI u hIndex n).le
  obtain ⟨z, χ, hχ, hm⟩ := hConc
  have hLocal := localCost_two_pi_of_concentration D hCompact hBubble hCost u hB
    (fun n ↦ hWindow (u n)) hχ hm
  obtain ⟨ψ, hψ, ⟨c⟩⟩ := hChain hCompact u hB fun n ↦ hWindow (u n)
  exact ⟨ψ, hψ, c,
    c.energy_add_cost_le (localCost_comp hLocal hψ.tendsto_atTop) (fun n ↦ hB (ψ n))⟩

/-- Nonnegative actual full indices of the regular levels make the total
index of every matched chain nonnegative, with stationary levels retained. -/
theorem chainIndex_nonneg_of_regular {δ : ℝ}
    (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (c : MatchedChain A L₀ L₁ input output) :
    0 ≤ Σm[c] := by
  unfold chainIndex
  exact Finset.sum_nonneg fun i _ ↦
    levelIndex_nonneg_of_regular D j₀ j₁ hRange₀ hRange₁ selection (c.level i)
      (hReg.2.2 (c.level i))

/-- A physical bubble budget lowers the full index by at least two.
This compares the original source and the actual retained matched chain. -/
theorem chainIndex_le_source_sub_two_of_bubble_budget
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output)
    (hBudget : c.energy + 2 * Real.pi ≤ u.energy) :
    Σm[c] ≤ m[u] - 2 := by
  have hId := hEI u c
  have hReal : (2 : ℝ) ≤ ((m[u] - Σm[c] : ℤ) : ℝ) := by
    by_contra hnot
    have hlt : ((m[u] - Σm[c] : ℤ) : ℝ) < 2 := lt_of_not_ge hnot
    have hprod := mul_lt_mul_of_pos_left hlt Real.pi_pos
    linarith
  have hInt : (2 : ℤ) ≤ m[u] - Σm[c] := by exact_mod_cast hReal
  omega

/-- At any constant full index below two, no sequence of strips can
concentrate.  The local bubble and retained-chain statements are supplied
here only to expose the proof; the next theorem constructs both. -/
theorem not_concentrates_of_constant_index_lt_two
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hBubble : CylindricalLocalBubble D A L₀ L₁ K)
    (hChain : CylindricalChainExtraction D A L₀ L₁ K)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    {k : ℤ} (hIndex : ∀ n, m[u n] = k) (hk : k < 2) : ¬ Concentrates D u := by
  intro hConc
  obtain ⟨ψ, _, c, hc⟩ := exists_retained_chain_bubble_budget_of_constant_index
    D j₀ j₁ hRange₀ hRange₁ selection hEI hCompact hWindow hCost hBubble hChain u hIndex hConc
  have hn := chainIndex_nonneg_of_regular D j₀ j₁ hRange₀ hRange₁ selection hReg c.toMatchedChain
  have hle := chainIndex_le_source_sub_two_of_bubble_budget D j₀ j₁ hRange₀ hRange₁ selection
    hEI (u 0) c.toMatchedChain hc
  rw [hIndex 0] at hle
  omega

/-- The no-concentration conclusion for the actual confined cylinder:
local first bubbles and matched profile extraction are derived from the
literal original zero-Hamiltonian datum and its closed transverse branes. -/
theorem not_concentrates_of_constant_index_lt_two_of_window
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    {k : ℤ} (hIndex : ∀ n, m[u n] = k) (hk : k < 2) : ¬ Concentrates D u :=
  not_concentrates_of_constant_index_lt_two D j₀ j₁ hRange₀ hRange₁ selection hEI hReg
    hCompact hWindow hCost
    (cylindricalLocalBubble_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K)
    (cylindricalChainExtraction_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁
      hFinite hTrans K) u hIndex hk

/-- Arbitrary translation choices and subsequences keep the same
index-one source and hence have no concentration at any source point.
The subsequence need not be strict for this conclusion. -/
theorem not_concentrates_shifted_index_one
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hBubble : CylindricalLocalBubble D A L₀ L₁ K)
    (hChain : CylindricalChainExtraction D A L₀ L₁ K)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    (hIndex : ∀ n, m[u n] = 1) (σ : ℕ → ℕ) (c : ℕ → ℝ) :
    ¬ Concentrates D (fun n ↦ (u (σ n)).longitudinalShift (c n)) := by
  apply not_concentrates_of_constant_index_lt_two D j₀ j₁ hRange₀ hRange₁ selection
    hEI hReg hCompact hWindow hCost hBubble hChain
    (fun n ↦ (u (σ n)).longitudinalShift (c n)) (k := 1) _ (by norm_num)
  intro n
  rw [levelIndex_longitudinalShift D j₀ j₁ hRange₀ hRange₁ selection hEI, hIndex]

end JainFirst.Pairwise.NativeCylindricalRigid
