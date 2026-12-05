module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles
public import JainFirst.Pairwise.NativeSelectedStageBubbleIndex
public import JainFirst.Unconditional.StageRegularity.Stationary.Main
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripDomain
import all JainFirst.StripCompactnessRescaling
import all JainFirst.NativeInterface.V2.Application

/-!
# The actual proper-stage index-two concentration alternative

For the same original selected family and retained weight, a concentration point
in a matched actual index-two selection saturates the sharp physical budget.
The true cross-ended Fredholm identity makes every selected profile have retained
index zero. Original regularity then makes it stationary. Essentiality forces
one level, and the sharp boundary/interior costs leave exactly one boundary
concentration point and no interior concentration. The source energy is exactly
`2π`. The original sequence, subsequence, centres and profiles are preserved.
No bubble-class equality, mass-conservation premise or stable-building model is
assumed or asserted.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients NativeStageConcentration
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance retainedChainConcentrationExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [Fintype V] [DecidableEq E] in
private theorem stationary_map_eq
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} (w : Strip A i o) (hw : ¬w.Nonstationary) :
    w.map = (chordStationaryStrip A i).map := by
  apply compactStripMap_ext
  intro s t
  have h := w.stripMap_eq_chord_of_not_nonstationary hw false (s, (t : ℝ))
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  change w.map (stripParameter s, chordParameter (t : ℝ)) = i.val (chordParameter (t : ℝ)) at h
  change w.map (stripParameter s, t) = i.val t
  simpa only [ht] using h

omit [Fintype V] [DecidableEq E] in
private theorem stationary_energy_zero
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} (w : Strip A i o) (hw : ¬w.Nonstationary) :
    w.energy = 0 := by
  have hm := stationary_map_eq G w hw
  unfold Strip.energy
  rw [hm]
  exact chordStationaryStrip_energy A i

/-- One actual concentration in the same matched index-two selection forces
one stationary retained-index-zero profile with exactly one boundary point.
The source energy, full equal exterior chords and physical profile map are
conclusions, not concentration or class-conservation hypotheses. -/
theorem ordinaryStage_indexTwo_selected_profiles_critical
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (source : Strip (P.data stage) input output)
    (hTwo : (selectedSection G φ P hw hs source).linearization.index = 2)
    {w : ℕ → Strip (P.data stage) input output} {N : ℕ}
    {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hA : ∀ n, (w n).energy ≤ source.energy)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hOut : output = (p 0).output)
    (hMatch : ∀ i : Fin N, (p i.castSucc).input = (p i.succ).output)
    (hIn : (p (Fin.last N)).input = input)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    N = 0 ∧ input = output ∧ source.energy = 2 * Real.pi ∧
      ∃ z : ℂ, (z.im = 0 ∨ z.im = 1) ∧ (p 0).concentration = {z} ∧
        (selectedSection G φ P hw hs (p 0).strip).linearization.index = 0 ∧
        ¬(p 0).strip.Nonstationary ∧ (p 0).strip.energy = 0 ∧
        (p 0).strip.map = (chordStationaryStrip (P.data stage) (p 0).input).map := by
  classical
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p hA hOrder
  have hDefect := energy_sub_sum_eq_pi_mul_selectedSection_index_defect
    G φ P hw hs source (fun i ↦ (p i).input) (fun i ↦ (p i).output)
    (fun i ↦ (p i).strip) hOut hMatch hIn
  rw [hTwo] at hDefect
  let index (i : Fin (N + 1)) := (selectedSection G φ P hw hs (p i).strip).linearization.index
  have hSurj (i : Fin (N + 1)) := surjective_selectedSection_of_retainedRegular
    G φ P hw hRegular stage hs (p i).input (p i).output (p i).strip
  have hD (i : Fin (N + 1)) :
      fderiv ℝ (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0 =
        (selectedSection G φ P hw hs (p i).strip).linearization :=
    (selectedSection G φ P hw hs (p i).strip).hasFDerivAt.fderiv
  have hNonneg (i : Fin (N + 1)) : 0 ≤ index i := by
    have h := nativeSelectedStage_chart_index_nonneg G φ P hw hs (p i).strip (hSurj i)
    rwa [hD i] at h
  have hAtomsNonneg (i) : 0 ≤ ∑ z ∈ (p i).concentration, cost z :=
    Finset.sum_nonneg fun z _ ↦ (cost_pos z).le
  have hPointCost (i) (z : ℂ) (hz : z ∈ (p i).concentration) :
      2 * Real.pi ≤ ∑ z ∈ (p i).concentration, cost z :=
    (two_pi_le_cost z).trans (Finset.single_le_sum (fun z _ ↦ (cost_pos z).le) hz)
  have hAtomTotal : 2 * Real.pi ≤ ∑ i, ∑ z ∈ (p i).concentration, cost z := by
    obtain ⟨i, z, hz⟩ := hConcentration
    exact (hPointCost i z hz).trans
      (Finset.single_le_sum (fun j _ ↦ hAtomsNonneg j) (Finset.mem_univ i))
  have hDefectLower : 2 * Real.pi ≤ source.energy - ∑ i, (p i).strip.energy := by
    have h := hSharp
    rw [Finset.sum_add_distrib] at h
    linarith
  have hSumNonneg : (0 : ℤ) ≤ ∑ i, index i := Finset.sum_nonneg fun i _ ↦ hNonneg i
  have hScaledNonpos : Real.pi * ((∑ i, index i : ℤ) : ℝ) ≤ 0 := by
    have h := hDefect
    change source.energy - ∑ i, (p i).strip.energy = Real.pi * ((2 - ∑ i, index i : ℤ) : ℝ) at h
    rw [Int.cast_sub, Int.cast_ofNat] at h
    nlinarith only [h, hDefectLower]
  have hSumZero : (∑ i, index i : ℤ) = 0 := by
    have hScaledZero := le_antisymm hScaledNonpos
      (mul_nonneg Real.pi_pos.le (Int.cast_nonneg hSumNonneg))
    have hReal := (mul_eq_zero.mp hScaledZero).resolve_left Real.pi_ne_zero
    exact_mod_cast hReal
  have hEachZero (i) : index i = 0 := by
    apply le_antisymm _ (hNonneg i)
    exact (Finset.single_le_sum (fun j _ ↦ hNonneg j) (Finset.mem_univ i)).trans_eq hSumZero
  have hStationary (i) : ¬(p i).strip.Nonstationary := by
    apply nativeSelectedStage_not_nonstationary_of_chart_index_nonpos G φ P hw hs (p i).strip (hSurj i)
    rw [hD i]
    exact (hEachZero i).le
  have hEnergyZero (i) : (p i).strip.energy = 0 := stationary_energy_zero G (p i).strip (hStationary i)
  have hEnergySumZero : (∑ i, (p i).strip.energy) = 0 := Finset.sum_eq_zero fun i _ ↦ hEnergyZero i
  have hCriticalEnergy : source.energy = 2 * Real.pi := by
    change source.energy - ∑ i, (p i).strip.energy = Real.pi * ((2 - ∑ i, index i : ℤ) : ℝ) at hDefect
    simpa only [hEnergySumZero, sub_zero, hSumZero, Int.cast_ofNat, mul_comm] using hDefect
  have hCriticalBudget : (∑ i, ((p i).strip.energy + ∑ z ∈ (p i).concentration, cost z)) ≤ 2 * Real.pi := by
    simpa only [hCriticalEnergy] using hSharp
  have hNonempty (i) : (p i).concentration.Nonempty := (p i).essential.resolve_right (hStationary i)
  have hAllAtoms (i) : 2 * Real.pi ≤ ∑ z ∈ (p i).concentration, cost z := by
    obtain ⟨z, hz⟩ := hNonempty i
    exact hPointCost i z hz
  have hAtomsBound : (∑ i, ∑ z ∈ (p i).concentration, cost z) ≤ 2 * Real.pi := by
    simpa only [hEnergyZero, zero_add] using hCriticalBudget
  have hCount : (((N + 1 : ℕ) : ℝ) * (2 * Real.pi)) ≤ 2 * Real.pi := by
    calc
      _ = ∑ _i : Fin (N + 1), (2 * Real.pi) := by simp
      _ ≤ ∑ i, ∑ z ∈ (p i).concentration, cost z := Finset.sum_le_sum fun i _ ↦ hAllAtoms i
      _ ≤ 2 * Real.pi := hAtomsBound
  have hLength : ((N + 1 : ℕ) : ℝ) ≤ 1 := by
    nlinarith [Real.pi_pos]
  have hLengthNat : N + 1 ≤ 1 := by exact_mod_cast hLength
  have hN : N = 0 := by omega
  refine ⟨hN, ?_⟩
  subst N
  have hBound : (∑ z ∈ (p 0).concentration, cost z) ≤ 2 * Real.pi := by
    change (∑ i : Fin 1, ∑ z ∈ (p i).concentration, cost z) ≤ 2 * Real.pi at hAtomsBound
    simpa only [Fin.sum_univ_one] using hAtomsBound
  have hCard : ((p 0).concentration.card : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
    calc
      _ = ∑ _z ∈ (p 0).concentration, (2 * Real.pi) := by simp
      _ ≤ ∑ z ∈ (p 0).concentration, cost z := Finset.sum_le_sum fun z _ ↦ two_pi_le_cost z
      _ ≤ 2 * Real.pi := hBound
  have hCardReal : ((p 0).concentration.card : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
  have hCardNat : (p 0).concentration.card ≤ 1 := by exact_mod_cast hCardReal
  have hCardPos := Finset.card_pos.2 (hNonempty 0)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (p 0).concentration.card = 1 by omega)
  have hzMem : z ∈ (p 0).concentration := by rw [hz]; exact Finset.mem_singleton_self z
  have hCost : cost z ≤ 2 * Real.pi :=
    (Finset.single_le_sum (fun z _ ↦ (cost_pos z).le) hzMem).trans hBound
  have hNotInterior : z.im ∉ Ioo (0 : ℝ) 1 := by
    intro hi
    simp only [cost, ite_eq_left hi] at hCost
    linarith [Real.pi_pos]
  have hBoundary : z.im = 0 ∨ z.im = 1 := by
    have hcc : z.im ∈ Icc (0 : ℝ) 1 := (p 0).concentration_subset hzMem
    rcases eq_or_lt_of_le hcc.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le hcc.2 with h' | h'
    · exact Or.inr h'
    exact (hNotInterior ⟨h, h'⟩).elim
  have hMap := stationary_map_eq G (p 0).strip (hStationary 0)
  have hEnds : (p 0).input = (p 0).output := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact ((p 0).strip.atOutput t).symm.trans
      ((congrArg (fun m ↦ m (chordStart, t)) hMap).trans
        ((chordStationaryStrip (P.data stage) (p 0).input).atOutput t)) |>.symm
  change (p 0).input = input at hIn
  exact ⟨hIn.symm.trans (hEnds.trans hOut.symm), hCriticalEnergy,
    z, hBoundary, hz, hEachZero 0, hStationary 0, hEnergyZero 0, hMap⟩

/-- Apply the concentration alternative to exactly the supplied original
fixed-index-two subsequence and selected profiles. The sharp source bound and
all complete chord matches are derived. Every original source has energy `2π`;
no re-extraction of the profile family is performed. -/
theorem ordinaryStage_indexTwo_sequence_selected_profiles_critical
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : NativeSelectedProfilesAlong G χ u σ c p)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    N = 0 ∧ input = output ∧ (∀ n, (u n).energy = 2 * Real.pi) ∧
      ∃ z : ℂ, (z.im = 0 ∨ z.im = 1) ∧ (p 0).concentration = {z} ∧
        (selectedSection G φ P hw hs (p 0).strip).linearization.index = 0 ∧
        ¬(p 0).strip.Nonstationary ∧ (p 0).strip.energy = 0 ∧
        (p 0).strip.map = (chordStationaryStrip (P.data stage) (p 0).input).map := by
  have hEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
      ((hk n).trans (hk 0).symm)
  have hA (n : ℕ) : ((u ∘ σ) n).energy ≤ (u 0).energy := (hEnergy (σ n)).le
  obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
    hA p hLevels.2.1.1 hLevels.2.2.2
  have hTwo : (selectedSection G φ P hw hs (u 0)).linearization.index = 2 := by
    have hD : fderiv ℝ (selectedSection G φ P hw hs (u 0)).chart.sectionMap 0 =
        (selectedSection G φ P hw hs (u 0)).linearization :=
      (selectedSection G φ P hw hs (u 0)).hasFDerivAt.fderiv
    rw [← hD]
    exact hk 0
  obtain ⟨hN, hEnds, hE, hProfile⟩ := ordinaryStage_indexTwo_selected_profiles_critical
    G φ P hw hRegular hs (u 0) hTwo hχ p hA hLevels.2.1.1 hOut hMatch hIn hConcentration
  exact ⟨hN, hEnds, fun n ↦ (hEnergy n).trans hE, hProfile⟩

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
