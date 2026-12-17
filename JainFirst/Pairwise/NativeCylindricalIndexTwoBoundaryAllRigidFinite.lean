module

public import JainFirst.Pairwise.NativeCylindricalRigidProfiles
public import JainFirst.Pairwise.NativeCylindricalRigidConvergence
public import JainFirst.Pairwise.NativeCylindricalRigidIsolation
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrierTopology
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# The single actual profile of an index-one cylindrical sequence

The confined extraction theorem supplies ordered profiles and residual
small local windows.  The physical no-concentration theorem removes each
selected concentration set.  Regularity then makes every selected level
contribute a positive full index, while the disjoint-footprint energy
budget and original relative energy-index identity bound their total by
one.  The result is one nonstationary full-endpoint native profile with
exactly the original energy and selected index.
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

local instance allRigidProfilesExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- **One complete selected profile for every index-one sequence.**
The selected profile is a native strip of the original datum, with the
complete original exterior chords, no concentration, the same full
selected index and physical energy, and uniformly vanishing residual
local windows.  No compactness of the entire noncompact target or
index-one energy identity is supplied as an input.

The local bubble and matched-chain extraction facts are constructed from
the datum.  The remaining Floer inputs are the selected relative
energy-index identity, regularity, the common compact window, and the
factor-derived bubble cost. -/
theorem exists_single_nonstationary_profile_index_one_of_window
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
    {input output : HamiltonianChord A L₀ L₁} 
    (u : ℕ → Strip A input output) (hNS : ∀ n, (u n).Nonstationary) (hIndex : ∀ n, m[u n] = 1) :
    ∃ (χ : ℝ), 0 < χ ∧ ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧
      ∃ p : ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D)
        (u ∘ σ) c χ,
        p.concentration = ∅ ∧ p.strip.Nonstationary ∧
        p.input = input ∧ p.output = output ∧
        p.strip.energy = (u 0).energy ∧ m[p.strip] = 1 ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          R ≤ |s - c n| → (u (σ n)).longitudinalWindowMass s 2 < ε := by
  classical
  have hB (n : ℕ) : (u n).energy ≤ (u 0).energy :=
    (energy_eq_first_of_constant_index D j₀ j₁ hRange₀ hRange₁ selection hEI u hIndex n).le
  have huK (n : ℕ) : range (u n).map ⊆ K := hWindow (u n)
  have he := cobordismFixedBoundary_fullAmbientInclusion_isometry D
  have he' := (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
  have hT := pointwise_transverse_of_chord_transverse D j₀ j₁ hRange₀ hRange₁ A hZero hTrans
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  have hBubble := cylindricalLocalBubble_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K
  have hChain := cylindricalChainExtraction_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁
    hFinite hTrans K
  obtain ⟨d, hd, hGap⟩ := exists_confined_analytic_energyGap A (hω D) he he' hL₀ hL₁
    hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hT hCompact
  obtain ⟨χ, hχ, hSel⟩ := exists_confined_selected_profiles A (hω D) he he' hL₀ hL₁
    hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact hd
    (fun {_ _} w hw hn ↦ hGap _ _ w hw hn)
  obtain ⟨N, σ, c, hσ, -, hOrder, -, hProf, hSmall⟩ := hSel u hB huK
  let p : ∀ i, ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D)
    (u ∘ σ) (c i) χ := fun i ↦ (hProf i).some
  have hZ (i : Fin N) : (p i).concentration = ∅ :=
    selected_concentration_eq_empty D (p i) hχ
      (not_concentrates_shifted_index_one D j₀ j₁ hRange₀ hRange₁ selection
        hEI hReg hCompact hWindow hCost hBubble hChain u hIndex σ (c i))
  have hNonstat (i : Fin N) : (p i).strip.Nonstationary :=
    selected_nonstationary_of_concentration_empty D (p i) (hZ i)
  cases N with
  | zero =>
    have hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          ((u ∘ σ) n).complexDensity z) < ε := by
      intro ε hε
      obtain ⟨R, -, hR⟩ := hSmall ε hε
      filter_upwards [hR] with n hn s
      exact hn s fun i ↦ i.elim0
    obtain ⟨n, hn⟩ := (eventually_stationary_of_all_windows_small_confined A he he' (hω D)
      hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hT hCompact (u ∘ σ)
      (fun n ↦ hB (σ n)) (fun n ↦ huK (σ n)) hMass).exists
    exact False.elim (hn (hNS (σ n)))
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := selected_finite_endpoints_confined A he he' (hω D) hL₀ hL₁
      hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact (u := u ∘ σ)
      (fun n ↦ hB (σ n)) (fun n ↦ huK (σ n)) p hOrder hSmall
    have hSep (i j : Fin (N + 1)) (hij : i ≠ j) :
        Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact tendsto_atTop_mono (fun n ↦ by rw [abs_sub_comm]; exact le_abs_self _)
          (hOrder i j h)
      · exact tendsto_atTop_mono (fun n ↦ le_abs_self _) (hOrder j i h)
    let chain : RetainedProfileChain (u ∘ σ) := {
      length := N
      center := c
      profile := fun i ↦ (p i).toRetainedProfile
      separated := hSep
      matched := hMatch
      output_eq := hOut.symm
      input_eq := hIn }
    have hEnergy : chain.toMatchedChain.energy ≤ (u 0).energy :=
      retainedChain_energy_le_of_uniform_bound D chain (fun n ↦ hB (σ n))
    have hN : N = 0 := chain_length_eq_zero_of_index_one D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg (u 0) (hIndex 0) chain.toMatchedChain hEnergy hNonstat
    subst N
    have hChainIndex : Σm[chain.toMatchedChain] = m[(p 0).strip] := by
      change (∑ i : Fin (0 + 1), m[(p i).strip]) = m[(p 0).strip]
      simp
    have hChainEnergy : chain.toMatchedChain.energy = (p 0).strip.energy := by
      change (∑ i : Fin (0 + 1), (p i).strip.energy) = (p 0).strip.energy
      simp
    have hLimitIndex : m[(p 0).strip] = 1 := by
      have hlo := levelIndex_pos_of_regular_nonstationary D j₀ j₁ hRange₀ hRange₁ selection
        (p 0).strip (hReg.2.2 (p 0).strip) (hNonstat 0)
      have hhi := chainIndex_le_source_of_energy_le D j₀ j₁ hRange₀ hRange₁ selection
        hEI (u 0) chain.toMatchedChain hEnergy
      rw [hIndex 0, hChainIndex] at hhi
      omega
    have hLimitEnergy : (p 0).strip.energy = (u 0).energy := by
      have hId := hEI (u 0) chain.toMatchedChain
      rw [hChainEnergy, hIndex 0, hChainIndex, hLimitIndex, sub_self, Int.cast_zero, mul_zero] at hId
      exact (sub_eq_zero.mp hId).symm
    refine ⟨χ, hχ, σ, c 0, hσ, p 0, hZ 0, hNonstat 0, ?_, hOut.symm,
      hLimitEnergy, hLimitIndex, ?_⟩
    · simpa using hIn
    · intro ε hε
      obtain ⟨R, hR, hSmallR⟩ := hSmall ε hε
      refine ⟨R, hR, ?_⟩
      filter_upwards [hSmallR] with n hn s hs
      apply hn s
      intro i
      have hi : i = (0 : Fin (0 + 1)) := by
        apply Fin.ext
        have hiBound := i.isLt
        omega
      simpa only [hi] using hs


variable
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)

include hEI hReg hCompact hWindow hCost hZero hηr hL₀ hL₁ hC₀ hC₁ hFinite hTrans

/-- Every actual index-one sequence has an index-one limit with the same
full endpoints and energy, at its own selected translation centres. Its
original quotient subsequence is eventually equal to that original limit. -/
theorem indexOne_nonstationary_subsequence_eventually_eq_of_window
    {input output : HamiltonianChord A L₀ L₁} 
    (u : ℕ → Strip A input output) (hNS : ∀ n, (u n).Nonstationary) (hIndex : ∀ n, m[u n] = 1) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip A input output) (hv : v.Nonstationary),
      StrictMono σ ∧ v.energy = (u 0).energy ∧ m[v] = 1 ∧
      Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
      Tendsto (fun n ↦ JainFirst.NativeInterface.V2.stripPoint A input output
        ⟨u (σ n), hNS (σ n)⟩)
        atTop (𝓝 (JainFirst.NativeInterface.V2.stripPoint A input output ⟨v, hv⟩)) ∧
      ∀ᶠ n in atTop, JainFirst.NativeInterface.V2.stripPoint A input output
        ⟨u (σ n), hNS (σ n)⟩ =
        JainFirst.NativeInterface.V2.stripPoint A input output ⟨v, hv⟩ := by
  obtain ⟨χ, _, σ, c, hσ, p, hZ, _, hIn, hOut, hEnergy, _, hSmall⟩ :=
    exists_single_nonstationary_profile_index_one_of_window D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg hCompact hWindow hCost hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans u hNS hIndex
  have hBound (n : ℕ) : (u (σ n)).energy ≤ (u 0).energy :=
    (energy_eq_first_of_constant_index D j₀ j₁ hRange₀ hRange₁ selection hEI u hIndex (σ n)).le
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  obtain ⟨v, hv, hMap, hStrip, hQuot⟩ := singleProfile_tendsto_quotient
    (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
    (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
    (hω D) hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact p
    hBound (fun n ↦ hWindow (u (σ n))) hZ hOut.symm hIn hSmall
    (fun n ↦ hNS (σ n))
  have hvEnergy : v.energy = (u 0).energy := by
    calc
      v.energy = p.strip.energy := by simp only [Strip.energy, hMap]
      _ = (u 0).energy := hEnergy
  have hvIndex : m[v] = 1 :=
    (levelIndex_eq_of_energy_eq D j₀ j₁ hRange₀ hRange₁ selection hEI v (u 0) hvEnergy).trans
      (hIndex 0)
  have hOpen := allStripsRegular_indexOne_isolated D j₀ j₁ hRange₀ hRange₁ selection
    hZero hηr hReg v hv hvIndex
  refine ⟨σ, c, v, hv, hσ, hvEnergy, hvIndex, hStrip, hQuot, ?_⟩
  exact hQuot.eventually (hOpen.mem_nhds (by simp))

/-- The complete original full-index-one translation quotient is finite
for every ordered pair of original chords, including coincident endpoints. -/
theorem selectedIndexOneQuotient_finite_of_window
    {input output : HamiltonianChord A L₀ L₁}  :
    (JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output 1).Finite := by
  classical
  by_contra hFiniteCarrier
  let : Infinite (JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output 1) :=
    not_finite_iff_infinite.mp hFiniteCarrier
  let f : ℕ ↪ JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output 1 :=
    Infinite.natEmbedding _
  have hRep (n : ℕ) : ∃ (u : Strip A input output) (hu : u.Nonstationary),
      m[u] = 1 ∧ JainFirst.NativeInterface.V2.stripPoint A input output ⟨u, hu⟩ = (f n).val := (f n).property
  choose u hu hOne hPoint using hRep
  obtain ⟨σ, _, v, hv, hσ, _, _, _, _, hEventually⟩ :=
    indexOne_nonstationary_subsequence_eventually_eq_of_window D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg hCompact hWindow hCost hZero hηr hL₀ hL₁ hC₀ hC₁ hFinite hTrans u hu hOne
  have hEventually' : ∀ᶠ n in atTop,
      (f (σ n)).val = JainFirst.NativeInterface.V2.stripPoint A input output ⟨v, hv⟩ := by
    filter_upwards [hEventually] with n hn
    exact (hPoint (σ n)).symm.trans hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually'
  have he : f (σ N) = f (σ (N + 1)) :=
    Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  exact (Nat.ne_of_lt (hσ (Nat.lt_succ_self N))) (f.injective he)

end JainFirst.Pairwise.NativeCylindricalRigid

/-- info: 'JainFirst.Pairwise.NativeCylindricalRigid.exists_single_nonstationary_profile_index_one_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalRigid.exists_single_nonstationary_profile_index_one_of_window

/-- info: 'JainFirst.Pairwise.NativeCylindricalRigid.indexOne_nonstationary_subsequence_eventually_eq_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalRigid.indexOne_nonstationary_subsequence_eventually_eq_of_window

/-- info: 'JainFirst.Pairwise.NativeCylindricalRigid.selectedIndexOneQuotient_finite_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalRigid.selectedIndexOneQuotient_finite_of_window
