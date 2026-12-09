module

public import JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles
public import JainFirst.Pairwise.NativeSelectedStageBubbleIndex
public import JainFirst.Pairwise.NativeSelectedStageChainEnergy
public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Unconditional.StageRegularity.Stationary.Main

/-!
# Concentration and breaking exclusion for the original selected stage

The physical sharp concentration budget and the genuine original retained
finite-chain energy-index identity exclude concentration at index one.
Regularity of every original retained profile then leaves one essential
level. The original source, selected profiles, full end chords and weight
are retained throughout.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageCompactness

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients NativeStageConcentration
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity NativeSelectedStageChain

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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- Every supplied matched actual selection from an original index-one
source has no concentration and exactly one level. Its physical budget
and cross-ended retained-index identity are both proved, at the same
original family and weight. No energy-index or compactness premise is used. -/
theorem ordinaryStage_indexOne_selected_profiles_singleton
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (source : Strip (P.data stage) input output)
    (hOne : (selectedSection G φ P hw hs source).linearization.index = 1)
    {w : ℕ → Strip (P.data stage) input output} {N : ℕ}
    {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hA : ∀ n, (w n).energy ≤ source.energy)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hOut : output = (p 0).output)
    (hMatch : ∀ i : Fin N, (p i.castSucc).input = (p i.succ).output)
    (hIn : (p (Fin.last N)).input = input) :
    (∀ i, (p i).concentration = ∅ ∧ (p i).strip.Nonstationary) ∧ N = 0 ∧
      (∑ i, (selectedSection G φ P hw hs (p i).strip).linearization.index) = 1 ∧
      (∑ i, (p i).strip.energy) = source.energy := by
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p hA hOrder
  have hMaslov := NativeSelectedStageChainFredholm.selectedSection_index_sub_sum_eq_maslov
    G φ P hw hs source (fun i ↦ (p i).input) (fun i ↦ (p i).output)
    (fun i ↦ (p i).strip) hOut hMatch hIn
  have hRelative := energy_sub_eq_pi_mul_closedMaslov G φ source
    (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    hOut hMatch hIn (stageNondegenerate G φ axes F aL P stage)
  rw [← hMaslov, hOne] at hRelative
  have hSurj (i : Fin (N + 1)) := surjective_selectedSection_of_retainedRegular
    G φ P hw hRegular stage hs (p i).input (p i).output (p i).strip
  have hD (i : Fin (N + 1)) :
      fderiv ℝ (selectedSection G φ P hw hs (p i).strip).chart.sectionMap 0 =
        (selectedSection G φ P hw hs (p i).strip).linearization :=
    (selectedSection G φ P hw hs (p i).strip).hasFDerivAt.fderiv
  have hNonneg (i : Fin (N + 1)) :
      0 ≤ (selectedSection G φ P hw hs (p i).strip).linearization.index := by
    have h := nativeSelectedStage_chart_index_nonneg G φ P hw hs (p i).strip (hSurj i)
    rwa [hD i] at h
  have hNS (i : Fin (N + 1)) (hZ : (p i).concentration = ∅) : (p i).strip.Nonstationary :=
    ordinaryStage_selected_profile_nonstationary_of_concentration_empty G φ (p i) hZ
  have hPositive (i : Fin (N + 1)) (hZ : (p i).concentration = ∅) :
      1 ≤ (selectedSection G φ P hw hs (p i).strip).linearization.index := by
    have h := nativeSelectedStage_chart_index_pos G φ P hw hs (p i).strip
      (hSurj i) (hNS i hZ)
    rw [hD i] at h
    omega
  obtain ⟨hZ, hN, hIndex, hEnergy⟩ := indexOne_concentration_budget
    (fun i ↦ (p i).strip.energy) (fun i ↦ (p i).concentration)
    (fun i ↦ (selectedSection G φ P hw hs (p i).strip).linearization.index)
    hNonneg hPositive hSharp hRelative
  exact ⟨fun i ↦ ⟨hZ i, hNS i (hZ i)⟩, hN, hIndex, hEnergy⟩

/-- Original index-one nonstationary sequences construct a single actual
selected profile with no concentration, the same full exterior chords,
the exact original source energy and retained index one. The selection
cost is fixed before the stage and source sequence. No energy cutoff,
concentration exclusion, index-additivity or finite-carrier premise occurs. -/
theorem ordinaryStage_indexOne_single_selected
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw) :
    ∃ χ > (0 : ℝ), ∀ (stage : Finset E) (hs : stage ≠ ∅)
      (input output : mixedStageChord G (P.data stage) stage)
      (u : ℕ → Strip (P.data stage) input output),
      (∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 1) →
      (∀ n, (u n).Nonstationary) →
      ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (p : ActualStageSelectedProfile G (u ∘ σ) c χ),
        StrictMono σ ∧ (∀ n, (u n).energy = (u 0).energy) ∧
        p.concentration = ∅ ∧ output = p.output ∧ p.input = input ∧
        p.strip.Nonstationary ∧ p.strip.energy = (u 0).energy ∧
        (selectedSection G φ P hw hs p.strip).linearization.index = 1 ∧
        (∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
          R ≤ |r - c n| → (u (σ n)).longitudinalWindowMass r 2 < η) := by
  obtain ⟨χ, hχ, _, _, hExtract⟩ :=
    ordinaryStage_fixedIndex_matched_profiles_with_budget G φ P hw 1
  refine ⟨χ, hχ, ?_⟩
  intro stage hs input output u hk hu
  have hConstant (n : ℕ) : (u n).energy = (u 0).energy :=
    nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
      ((hk n).trans (hk 0).symm)
  obtain ⟨N, σ, c, p, _, hLevels, _, _, hOut, hMatch, hIn⟩ :=
    hExtract stage hs input output u hk hu
  have hD : fderiv ℝ (selectedSection G φ P hw hs (u 0)).chart.sectionMap 0 =
      (selectedSection G φ P hw hs (u 0)).linearization :=
    (selectedSection G φ P hw hs (u 0)).hasFDerivAt.fderiv
  have hOne : (selectedSection G φ P hw hs (u 0)).linearization.index = 1 := by
    rw [← hD]
    exact hk 0
  obtain ⟨hZ, hN, hIndex, hEnergy⟩ := ordinaryStage_indexOne_selected_profiles_singleton
    G φ P hw hRegular hs (u 0) hOne hχ p (fun n ↦ (hConstant (σ n)).le)
    hLevels.2.1.1 hOut hMatch hIn
  subst N
  refine ⟨σ, c 0, p 0, hLevels.1, hConstant, (hZ 0).1, hOut, ?_, (hZ 0).2, ?_, ?_, ?_⟩
  · simpa using hIn
  · exact (Fin.sum_univ_one (fun i : Fin 1 ↦ (p i).strip.energy)).symm.trans hEnergy
  · exact (Fin.sum_univ_one
      (fun i : Fin 1 ↦ (selectedSection G φ P hw hs (p i).strip).linearization.index)).symm.trans hIndex
  intro η hη
  obtain ⟨R, hR, hTail⟩ := hLevels.2.2.2 η hη
  refine ⟨R, hR, ?_⟩
  filter_upwards [hTail] with n hn r hr
  apply hn r
  intro i
  have hi : i = 0 := Fin.ext (by have hi := i.isLt; omega)
  simpa only [hi] using hr

end JainFirst.Pairwise.NativeSelectedStageCompactness
