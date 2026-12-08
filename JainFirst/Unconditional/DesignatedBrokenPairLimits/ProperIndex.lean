module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy
public import JainFirst.Pairwise.NativeSelectedStageBubbleIndex
public import JainFirst.Pairwise.NativeSelectedStageRegularIsolation

/-!
The index budget for the *given* bubble-free chain on an original
proper stage. The assumption is the native energy-limit clause, not
an energy bound below the first bubble threshold or a classification
of index-two limits.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedStageChainFredholm
open JainFirst.Pairwise.NativeSelectedStageQuotient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance properExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem two_levels_of_positive_index_budget {N : ℕ} (hN : 0 < N)
    (k : Fin (N+1) → ℤ) (hk : ∀ i, 0 < k i) (hSum : (∑ i,k i) = 2) :
    N = 1 ∧ ∀ i,k i = 1 := by
  have hLe : (∑ _i : Fin (N+1),(1:ℤ)) ≤ ∑ i,k i :=
    Finset.sum_le_sum (fun i _ ↦ by have hi := hk i; omega)
  rw [hSum] at hLe
  have hBound : ((N+1:ℕ):ℤ) ≤ 2 := by simpa using hLe
  have hn : N = 1 := by omega
  refine ⟨hn,?_⟩
  subst N
  rw [Fin.sum_univ_two] at hSum
  have hzero := hk 0
  have hone := hk 1
  intro i
  fin_cases i
  · change k 0 = 1
    omega
  · change k 1 = 1
    omega

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Exact all-nonstationary index-two classification for the supplied
physical chain at a nonempty ordinary stage: each native retained
derivative has index one and the class of that very strip is isolated.
The full chord identities are outer paths and the original chain
matching, not an equality of starting-point evaluations. -/
theorem proper_stage_indexTwo_given_matched_levels
    {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input output : mixedStageChord G (P.data s) s}
    (sample : ℕ → Strip (P.data s) input output)
    (hSample : ∀ n,(selectedSection G φ P hw hs (sample n)).linearization.index = 2)
    {N : ℕ} (hN : 0 < N)
    (inputs outputs : Fin (N+1) → mixedStageChord G (P.data s) s)
    (v : ∀ i, Strip (P.data s) (inputs i) (outputs i))
    (hNonstat : ∀ i,(v i).Nonstationary)
    (hOut : output = outputs 0) (hMatch : ∀ i : Fin N,inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    (hEnergy : Tendsto (fun n ↦ (sample n).energy) atTop (𝓝 (∑ i,(v i).energy))) :
    N = 1 ∧ ∀ i,
      (selectedSection G φ P hw hs (v i)).linearization.index = 1 ∧
        IsOpen ({stripPoint (P.data s) (inputs i) (outputs i) ⟨v i,hNonstat i⟩} :
          Set (Floer.StripModuli (inputs i) (outputs i))) := by
  have hFixed (n : ℕ) : (sample n).energy = (sample 0).energy :=
    nativeSelectedStage_fixedIndex_energy_eq G φ P hw hs (sample n) (sample 0)
      ((hSample n).trans (hSample 0).symm)
  have hSource : Tendsto (fun n ↦ (sample n).energy) atTop (𝓝 (sample 0).energy) :=
    tendsto_const_nhds.congr fun n ↦ (hFixed n).symm
  have hEnergyEq := tendsto_nhds_unique hSource hEnergy
  let k (i : Fin (N+1)) := (selectedSection G φ P hw hs (v i)).linearization.index
  have hDef := energy_sub_sum_eq_pi_mul_selectedSection_index_defect
    G φ P hw hs (sample 0) inputs outputs v hOut hMatch hIn
  rw [hEnergyEq,hSample 0,sub_self] at hDef
  have hCast : ((2 - (∑ i,k i) : ℤ):ℝ) = 0 :=
    (mul_eq_zero.mp hDef.symm).resolve_left Real.pi_ne_zero
  have hDifference : (2:ℤ) - ∑ i,k i = 0 := by exact_mod_cast hCast
  have hPos (i : Fin (N+1)) : 0 < k i := by
    have hD : fderiv ℝ (selectedSection G φ P hw hs (v i)).chart.sectionMap 0 =
        (selectedSection G φ P hw hs (v i)).linearization :=
      (selectedSection G φ P hw hs (v i)).hasFDerivAt.fderiv
    have hh := nativeSelectedStage_chart_index_pos G φ P hw hs (v i)
      (hRegular s hs (inputs i) (outputs i) (v i) (hNonstat i)) (hNonstat i)
    rw [hD] at hh
    exact hh
  obtain ⟨hTwo,hOne⟩ := two_levels_of_positive_index_budget hN k hPos (sub_eq_zero.mp hDifference).symm
  exact ⟨hTwo,fun i ↦ ⟨hOne i,retainedRegular_selectedStage_isolated_of_index_one
    G φ P hw hRegular hs (v i) (hNonstat i) (hOne i)⟩⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.two_levels_of_positive_index_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.two_levels_of_positive_index_budget

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.proper_stage_indexTwo_given_matched_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.proper_stage_indexTwo_given_matched_levels
