module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ProperIndex
public import JainFirst.Unconditional.StageRegularity.Stationary.Main
public import JainFirst.Pairwise.NativeRestoredStageEnergyAdd
import all JainFirst.Pairwise.NativeRestoredStageEnergyAdd

/-! At a proper selected stage the exact full index loss of an arbitrary
matched physical chain controls the genuine total bubble energy. No
one-principal assumption or diagonal exterior premise is necessary. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedStageChainFredholm
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Saturation at the first bubble cost, on a literal nonempty ordinary
selected datum. It forces every original main strip to be stationary,
and the bubble energy is exactly two pi. -/
theorem proper_stage_index_two_real_bubble_mass
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input output : mixedStageChord G (P.data s) s}
    (source : Floer.Strip (P.data s) input output)
    (hIdx : (selectedSection G φ P hw hs source).linearization.index = 2)
    {N : ℕ} (inputs outputs : Fin (N+1) → mixedStageChord G (P.data s) s)
    (v : ∀ j, Floer.Strip (P.data s) (inputs j) (outputs j))
    (hOut : output = outputs 0) (hMatch : ∀ j : Fin N,inputs j.castSucc = outputs j.succ)
    (hIn : inputs (Fin.last N) = input)
    (bubbleMass : ℝ) (hMass : source.energy = (∑ j,(v j).energy) + bubbleMass)
    (hPositiveCost : 2 * Real.pi ≤ bubbleMass) :
    bubbleMass = 2 * Real.pi ∧
      ∀ j, (selectedSection G φ P hw hs (v j)).linearization.index = 0 ∧
        ¬ (v j).Nonstationary ∧ (v j).energy = 0 := by
  let k (j : Fin (N+1)) := (selectedSection G φ P hw hs (v j)).linearization.index
  have hRegular' (j : Fin (N+1)) :
      Surjective (selectedSection G φ P hw hs (v j)).linearization :=
    surjective_selectedSection_of_retainedRegular G φ P hw hRegular s hs (inputs j) (outputs j) (v j)
  have hDerivative (j : Fin (N+1)) :
      fderiv ℝ (selectedSection G φ P hw hs (v j)).chart.sectionMap 0 =
        (selectedSection G φ P hw hs (v j)).linearization :=
    (selectedSection G φ P hw hs (v j)).hasFDerivAt.fderiv
  have hk (j : Fin (N+1)) : 0 ≤ k j := by
    have h := nativeSelectedStage_chart_index_nonneg G φ P hw hs (v j) (hRegular' j)
    rwa [hDerivative j] at h
  have hd := energy_sub_sum_eq_pi_mul_selectedSection_index_defect G φ P hw hs source inputs
    outputs v hOut hMatch hIn
  rw [hMass,hIdx,add_sub_cancel_left] at hd
  change bubbleMass = Real.pi * (((2 : ℤ) - ∑ j,k j : ℤ) : ℝ) at hd
  have hSum₀ : 0 ≤ ∑ j,k j := Finset.sum_nonneg fun j _ ↦ hk j
  have hSum : (∑ j,k j) = 0 := by
    by_contra hne
    have hInt : (1 : ℤ) ≤ ∑ j,k j := by omega
    have hReal : (1 : ℝ) ≤ ((∑ j,k j : ℤ) : ℝ) := by exact_mod_cast hInt
    rw [Int.cast_sub,Int.cast_ofNat] at hd
    have hb : Real.pi * (2:ℝ) ≤ Real.pi * (2 - ((∑ j,k j : ℤ) : ℝ)) :=
      (by simpa only [mul_comm] using hPositiveCost : Real.pi * (2:ℝ) ≤ bubbleMass).trans_eq hd
    have hContra := le_of_mul_le_mul_left hb Real.pi_pos
    linarith
  have hEq j : k j = 0 := by
    have hle : k j ≤ ∑ i,k i := Finset.single_le_sum (fun i _ ↦ hk i) (Finset.mem_univ j)
    rw [hSum] at hle
    exact le_antisymm hle (hk j)
  refine ⟨?_,fun j ↦ ⟨hEq j,?_⟩⟩
  · rw [hSum] at hd
    simpa only [sub_zero,Int.cast_ofNat,mul_comm] using hd
  · have hn := nativeSelectedStage_not_nonstationary_of_chart_index_nonpos G φ P hw hs
      (v j) (hRegular' j) (by rw [hDerivative j]; exact (hEq j).le)
    exact ⟨hn,NativeRestoredStage.stageStrip_energy_eq_zero_of_not_nonstationary G
      (v j) hn⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.proper_stage_index_two_real_bubble_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.proper_stage_index_two_real_bubble_mass
