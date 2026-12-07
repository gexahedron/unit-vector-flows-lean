module

public import JainFirst.Unconditional.CrossBlock.TotalIndex

/-!
# Index-two bounds for the same actual cylindrical profile chain

This is the numerical attachment used after the literal confined profile
extraction, not a compactification or gluing axiom. Every term is the full
index of the retained section of the SAME datum at the original weight.
No chain, intermediate chord, endpoint or weight is replaced.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CrossBlock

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

local instance indexTwoBoundaryExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- The arithmetic consequence of the relative energy-index identity
requires no geometric profile extraction imports. -/
private theorem chainIndex_bound_from_energy
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output) (hEnergy : c.energy ≤ u.energy) :
    Σm[c] ≤ m[u] := by
  have hNonneg : 0 ≤ Real.pi * ((m[u] - Σm[c] : ℤ) : ℝ) := by
    rw [← hEI u c]
    exact sub_nonneg.mpr hEnergy
  have hInt : (0 : ℤ) ≤ m[u] - Σm[c] := by
    exact_mod_cast nonneg_of_mul_nonneg_right hNonneg Real.pi_pos
  exact sub_nonneg.mp hInt

/-- A nonstationary retained chain below an index-two source has at most
one breaking, i.e. at most two actual levels. -/
theorem chain_length_le_one_of_index_two
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hIndex : m[u] = 2) (c : MatchedChain A L₀ L₁ input output)
    (hEnergy : c.energy ≤ u.energy) (hNonstat : ∀ i, (c.level i).Nonstationary) :
    c.length ≤ 1 := by
  have hOne (i : Fin (c.length + 1)) : (1 : ℤ) ≤ m[c.level i] := by
    have hPos := levelIndex_pos_of_regular_nonstationary D j₀ j₁ hRange₀ hRange₁ selection
      (c.level i) (hReg.2.2 (c.level i)) (hNonstat i)
    omega
  have hSum : ((c.length + 1 : ℕ) : ℤ) ≤ Σm[c] := by
    calc
      ((c.length + 1 : ℕ) : ℤ) = ∑ _i : Fin (c.length + 1), (1 : ℤ) := by simp
      _ ≤ Σm[c] := Finset.sum_le_sum fun i _ ↦ hOne i
  have hle := chainIndex_bound_from_energy
    D j₀ j₁ hRange₀ hRange₁ selection hEI u c hEnergy
  rw [hIndex] at hle
  omega

/-- Once a genuine retained chain has a breaking, both levels have full
index exactly one, and their energies sum to the original energy. This
uses only the existing one-sided footprint budget and the same original
relative energy-index identity; no no-neck equality is an input. -/
theorem broken_chain_index_one_and_energy
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hIndex : m[u] = 2) (c : MatchedChain A L₀ L₁ input output)
    (hEnergy : c.energy ≤ u.energy) (hNonstat : ∀ i, (c.level i).Nonstationary)
    (hBroken : 0 < c.length) :
    c.length = 1 ∧ (∀ i, m[c.level i] = 1) ∧ c.energy = u.energy := by
  have hLength : c.length = 1 := by
    have hle := chain_length_le_one_of_index_two D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg u hIndex c hEnergy hNonstat
    omega
  have hOne (i : Fin (c.length + 1)) : (1 : ℤ) ≤ m[c.level i] := by
    have hPos := levelIndex_pos_of_regular_nonstationary D j₀ j₁ hRange₀ hRange₁ selection
      (c.level i) (hReg.2.2 (c.level i)) (hNonstat i)
    omega
  have hLower : (2 : ℤ) ≤ Σm[c] := by
    calc
      (2 : ℤ) = ∑ _i : Fin (c.length + 1), (1 : ℤ) := by simp [hLength]
      _ ≤ Σm[c] := Finset.sum_le_sum fun i _ ↦ hOne i
  have hUpper := chainIndex_bound_from_energy
    D j₀ j₁ hRange₀ hRange₁ selection hEI u c hEnergy
  have hTotal : Σm[c] = 2 := by rw [hIndex] at hUpper; omega
  have hZero : (∑ i : Fin (c.length + 1), (m[c.level i] - 1)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change Σm[c] - (∑ _i : Fin (c.length + 1), (1 : ℤ)) = 0
    simp [hTotal, hLength]
  have hEach : ∀ i : Fin (c.length + 1), m[c.level i] = 1 := by
    intro i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin (c.length + 1)))) ↦
        sub_nonneg.mpr (hOne j))).mp hZero i (Finset.mem_univ i)
    omega
  refine ⟨hLength, hEach, ?_⟩
  have hId := hEI u c
  rw [hIndex, hTotal, sub_self, Int.cast_zero, mul_zero] at hId
  exact (sub_eq_zero.mp hId).symm

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.chain_length_le_one_of_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.chain_length_le_one_of_index_two

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.broken_chain_index_one_and_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.broken_chain_index_one_and_energy
