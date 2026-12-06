module

public import JainFirst.Pairwise.NativeBaseStageLimitingIndex
public import JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscSource
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripDomain
import all JainFirst.StripCompactnessRescaling

/-!
# Original base-stage selected profiles at full index one and two

The literal vertex-product indices and physical energy identity apply to
exactly the original graph profiles, centres and selected subsequence. At
index one the sharp physical concentration budget excludes every bubble.
At index two a concentration forces one stationary principal with one
boundary point, equal full exterior chords and original energy `2π`.

The critical constructor retains the same `σ`, shift and principal map and
feeds the existing all-stage physical first-disc construction. No independent
factor extraction, conservation assumption or replacement profile is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GraphCoefficients
  NativeStageConcentration NativeSelectedStageFirstDisc
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

private theorem indexOne_concentration_budget
    {N : ℕ} (E : Fin (N + 1) → ℝ) (Z : Fin (N + 1) → Finset ℂ)
    (index : Fin (N + 1) → ℤ) {A : ℝ}
    (hNonneg : ∀ i, 0 ≤ index i)
    (hPositive : ∀ i, Z i = ∅ → 1 ≤ index i)
    (hBudget : (∑ i, (E i + ∑ z ∈ Z i, cost z)) ≤ A)
    (hRelative : A - ∑ i, E i = Real.pi * ((1 - ∑ i, index i : ℤ) : ℝ)) :
    (∀ i, Z i = ∅) ∧ N = 0 ∧ (∑ i, index i) = 1 ∧ (∑ i, E i) = A := by
  classical
  have hCost (i : Fin (N + 1)) : 0 ≤ ∑ z ∈ Z i, cost z :=
    Finset.sum_nonneg fun z _ ↦ (cost_pos z).le
  have hIndex : 0 ≤ ∑ i, index i := Finset.sum_nonneg fun i _ ↦ hNonneg i
  have hIndexR : 0 ≤ ((∑ i, index i : ℤ) : ℝ) := by exact_mod_cast hIndex
  have hRel : A - ∑ i, E i = Real.pi * (1 - ((∑ i, index i : ℤ) : ℝ)) := by
    simpa only [Int.cast_sub, Int.cast_one] using hRelative
  rw [Finset.sum_add_distrib] at hBudget
  have hAtomBound : (∑ i, ∑ z ∈ Z i, cost z) ≤ Real.pi := by
    nlinarith [mul_nonneg Real.pi_pos.le hIndexR]
  have hZ (i : Fin (N + 1)) : Z i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro z hz
    have hzCost : 2 * Real.pi ≤ ∑ z ∈ Z i, cost z :=
      (two_pi_le_cost z).trans
        (Finset.single_le_sum (fun w _ ↦ (cost_pos w).le) hz)
    have hiCost : (∑ z ∈ Z i, cost z) ≤ ∑ j, ∑ z ∈ Z j, cost z :=
      Finset.single_le_sum (fun j _ ↦ hCost j) (Finset.mem_univ i)
    linarith [Real.pi_pos]
  have hCount : ((N + 1 : ℕ) : ℤ) ≤ ∑ i, index i := by
    calc
      ((N + 1 : ℕ) : ℤ) = ∑ _i : Fin (N + 1), (1 : ℤ) := by simp
      _ ≤ ∑ i, index i := Finset.sum_le_sum fun i _ ↦ hPositive i (hZ i)
  have hEnergy : (∑ i, E i) ≤ A := by
    simpa only [hZ, Finset.sum_empty, Finset.sum_const_zero, add_zero] using hBudget
  have hOneLe : (∑ i, index i) ≤ 1 := by
    have hm : 0 ≤ Real.pi * (1 - ((∑ i, index i : ℤ) : ℝ)) := by
      rw [← hRel]
      exact sub_nonneg.2 hEnergy
    have hs : ((∑ i, index i : ℤ) : ℝ) ≤ 1 :=
      sub_nonneg.1 (nonneg_of_mul_nonneg_right hm Real.pi_pos)
    exact_mod_cast hs
  have hN : N = 0 := by omega
  have hSum : (∑ i, index i) = 1 := by omega
  refine ⟨hZ, hN, hSum, ?_⟩
  rw [hSum, sub_self, Int.cast_zero, mul_zero] at hRelative
  exact (sub_eq_zero.mp hRelative).symm

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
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

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem stationary_energy_zero
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} (w : Strip A i o) (hw : ¬w.Nonstationary) :
    w.energy = 0 := by
  have hm := stationary_map_eq G w hw
  unfold Strip.energy
  rw [hm]
  exact chordStationaryStrip_energy A i

/-- Every supplied matched actual selection from an original index-one
source has no concentration and exactly one level. Its physical budget
and cross-ended retained-index identity are both proved, at the same
original family and weight. No energy-index or compactness premise is used. -/
theorem base_indexOne_selected_profiles_singleton
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ)
    {input output : mixedStageChord G (P.data ∅) ∅}
    (source : Strip (P.data ∅) input output)
    (hOne : baseIndex G φ P S source = 1)
    {w : ℕ → Strip (P.data ∅) input output} {N : ℕ}
    {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hA : ∀ n, (w n).energy ≤ source.energy)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hOut : output = (p 0).output)
    (hMatch : ∀ i : Fin N, (p i.castSucc).input = (p i.succ).output)
    (hIn : (p (Fin.last N)).input = input) :
    (∀ i, (p i).concentration = ∅ ∧ (p i).strip.Nonstationary) ∧ N = 0 ∧
      (∑ i, baseIndex G φ P S (p i).strip) = 1 ∧
      (∑ i, (p i).strip.energy) = source.energy := by
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p hA hOrder
  have hRelative := base_energy_sub_sum_eq_pi_mul_index_defect G φ P S source
    (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip) hOut hMatch hIn
  rw [hOne] at hRelative
  have hNonneg (i : Fin (N + 1)) : 0 ≤ baseIndex G φ P S (p i).strip :=
    baseIndex_nonneg G φ P S (p i).strip
  have hNS (i : Fin (N + 1)) (hZ : (p i).concentration = ∅) : (p i).strip.Nonstationary :=
    ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) hZ
  have hPositive (i : Fin (N + 1)) (hZ : (p i).concentration = ∅) :
      1 ≤ baseIndex G φ P S (p i).strip := baseIndex_pos G φ P S (p i).strip (hNS i hZ)
  obtain ⟨hZ, hN, hIndex, hEnergy⟩ := indexOne_concentration_budget
    (fun i ↦ (p i).strip.energy) (fun i ↦ (p i).concentration)
    (fun i ↦ baseIndex G φ P S (p i).strip)
    hNonneg hPositive hSharp hRelative
  exact ⟨fun i ↦ ⟨hZ i, hNS i (hZ i)⟩, hN, hIndex, hEnergy⟩

/-- One actual concentration in the same matched index-two selection forces
one stationary retained-index-zero profile with exactly one boundary point.
The source energy, full equal exterior chords and physical profile map are
conclusions, not concentration or class-conservation hypotheses. -/
theorem base_indexTwo_selected_profiles_critical
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ)
    {input output : mixedStageChord G (P.data ∅) ∅}
    (source : Strip (P.data ∅) input output)
    (hTwo : baseIndex G φ P S source = 2)
    {w : ℕ → Strip (P.data ∅) input output} {N : ℕ}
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
        baseIndex G φ P S (p 0).strip = 0 ∧
        ¬(p 0).strip.Nonstationary ∧ (p 0).strip.energy = 0 ∧
        (p 0).strip.map = (chordStationaryStrip (P.data ∅) (p 0).input).map := by
  classical
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p hA hOrder
  have hDefect := base_energy_sub_sum_eq_pi_mul_index_defect
    G φ P S source (fun i ↦ (p i).input) (fun i ↦ (p i).output)
    (fun i ↦ (p i).strip) hOut hMatch hIn
  rw [hTwo] at hDefect
  let index (i : Fin (N + 1)) := baseIndex G φ P S (p i).strip
  have hNonneg (i : Fin (N + 1)) : 0 ≤ index i :=
    baseIndex_nonneg G φ P S (p i).strip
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
    intro hi
    have hPos := baseIndex_pos G φ P S (p i).strip hi
    have hZero := hEachZero i
    change baseIndex G φ P S (p i).strip = 0 at hZero
    omega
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
        ((chordStationaryStrip (P.data ∅) (p 0).input).atOutput t)) |>.symm
  change (p 0).input = input at hIn
  exact ⟨hIn.symm.trans (hEnds.trans hOut.symm), hCriticalEnergy,
    z, hBoundary, hz, hEachZero 0, hStationary 0, hEnergyZero 0, hMap⟩

/-- Apply the concentration alternative to exactly the supplied original
fixed-index-two subsequence and selected profiles. The sharp source bound and
all complete chord matches are derived. Every original source has energy `2π`;
no re-extraction of the profile family is performed. -/
theorem base_indexTwo_sequence_selected_profiles_critical
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ)
    {input output : mixedStageChord G (P.data ∅) ∅}
    (u : ℕ → Strip (P.data ∅) input output)
    (hk : ∀ n, baseIndex G φ P S (u n) = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : NativeSelectedProfilesAlong G χ u σ c p)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    N = 0 ∧ input = output ∧ (∀ n, (u n).energy = 2 * Real.pi) ∧
      ∃ z : ℂ, (z.im = 0 ∨ z.im = 1) ∧ (p 0).concentration = {z} ∧
        baseIndex G φ P S (p 0).strip = 0 ∧
        ¬(p 0).strip.Nonstationary ∧ (p 0).strip.energy = 0 ∧
        (p 0).strip.map = (chordStationaryStrip (P.data ∅) (p 0).input).map := by
  have hEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    base_fixedIndex_energy_eq G φ P S (u n) (u 0)
      ((hk n).trans (hk 0).symm)
  have hA (n : ℕ) : ((u ∘ σ) n).energy ≤ (u 0).energy := (hEnergy (σ n)).le
  obtain ⟨hOut, hMatch, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P
    hA p hLevels.2.1.1 hLevels.2.2.2
  obtain ⟨hN, hEnds, hE, hProfile⟩ := base_indexTwo_selected_profiles_critical
    G φ P S (u 0) (hk 0) hχ p hA hLevels.2.1.1 hOut hMatch hIn hConcentration
  exact ⟨hN, hEnds, fun n ↦ (hEnergy n).trans hE, hProfile⟩

/-- The original index-two theorem constructs the critical output from the
supplied selection. The chosen subsequence, shift and physical principal map
are explicitly retained; no local-disc or stationary-main hypothesis is used. -/
theorem base_criticalBoundaryProfile_of_selected
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (S : LocalIndexSystem (F.data aL) δ)
    {input output : mixedStageChord G (P.data ∅) ∅}
    (u : ℕ → Strip (P.data ∅) input output)
    (hk : ∀ n, baseIndex G φ P S (u n) = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : NativeSelectedProfilesAlong G χ u σ c p)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    ∃ C : CriticalBoundaryProfile G u,
      C.subsequence = σ ∧ C.shift = c 0 ∧ C.profile.strip.map = (p 0).strip.map := by
  obtain ⟨hN, hEnds, hEnergy, z, hBoundary, hZ, -, hStationary, hZero, -⟩ :=
    base_indexTwo_sequence_selected_profiles_critical G φ P S
      u hk hχ p hLevels hConcentration
  subst N
  have hA (n : ℕ) : ((u ∘ σ) n).energy ≤ 2 * Real.pi := (hEnergy (σ n)).le
  obtain ⟨hOut, -, hIn⟩ := ordinaryStage_selected_profile_endpoints G φ P hA p
    hLevels.2.1.1 hLevels.2.2.2
  have hLast : (Fin.last 0 : Fin (0 + 1)) = 0 := by
    apply Fin.ext
    rfl
  have hInput : (p 0).input = input := by
    exact (congrArg (fun i : Fin (0 + 1) ↦ (p i).input) hLast).symm.trans hIn
  refine ⟨{
    cost := χ
    cost_pos := hχ
    subsequence := σ
    strictMono := hLevels.1
    shift := c 0
    profile := p 0
    point := z
    boundary := hBoundary
    concentration_eq := hZ
    input_eq := hInput
    output_eq := hOut.symm
    energy_zero := hZero
    stationary := (stationaryStrip_iff_not_nonstationary (P.data ∅) _).2 hStationary
    source_ends := hEnds
    source_energy := hEnergy
    residual_mass := ?_ }, rfl, rfl, rfl⟩
  intro η hη
  obtain ⟨R, hR, hSmall⟩ := hLevels.2.2.2 η hη
  refine ⟨R, hR, hSmall.mono fun n hn s hs ↦ hn s ?_⟩
  intro i
  have hi : i = 0 := by
    apply Fin.ext
    omega
  simpa only [hi] using hs

end JainFirst.Pairwise.NativeBaseStageLimiting
