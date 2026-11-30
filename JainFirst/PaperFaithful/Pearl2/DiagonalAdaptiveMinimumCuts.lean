module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! Actual shifted antipodal convergence for the new specified trine datum. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local notation "F" => trineShearMorseFunction
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₁" => trineShearMorsePoint (1 : Fin 4)

private theorem continuous_morseValueAt (t : ℝ) : Continuous (fun x : TrineLevel ↦ F (Φ t x)) :=
  continuous_morseFunction.comp ((Φ).continuous_toFun t)

private theorem value_ge_one_of_stable_one {y : TrineLevel} (hy : y ∈ (Φ).stableSet p₁) (t : ℝ) :
    1 ≤ F (Φ t y) := by
  have hy' : Φ t y ∈ (Φ).stableSet p₁ := (Flow.apply_mem_stableSet_iff Φ t).2 hy
  have hlim : Tendsto (fun s : ℝ ↦ F (Φ s (Φ t y))) atTop (𝓝 1) := by
    simpa only [trineShearMorsePoint_value, Fin.val_one, Nat.cast_one, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hy')
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  simpa only [Flow.map_zero_apply] using trineAdaptiveField_adapted.antitone_flow (Φ t y) hs

private theorem exists_midpoint {y : TrineLevel} (hy : y ∈ (Φ).stableSet p₀) (h : (1 : ℝ) / 2 < F y) :
    ∃ t : ℝ, 0 ≤ t ∧ F (Φ t y) = (1 : ℝ) / 2 := by
  have hlim : Tendsto (fun t : ℝ ↦ F (Φ t y)) atTop (𝓝 0) := by
    simpa only [trineShearMorsePoint_value, Fin.val_zero, Nat.cast_zero, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hy)
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hc : Continuous (fun s : ℝ ↦ F (Φ s y)) := continuous_morseFunction.comp
    ((Φ).continuous continuous_id continuous_const)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht hc.continuousOn
    ⟨hsmall.le, by simpa only [Flow.map_zero_apply] using h.le⟩
  exact ⟨s, hs.1, he⟩

private theorem midpoint_stable_minimum {x : TrineLevel} (hx : F x = (1 : ℝ) / 2) :
    x ∈ (Φ).stableSet p₀ := by
  apply trineAdaptiveField_adapted.mem_stableSet_of_forall_mem trineShearMorseFunction_isMorse
    (K := F ⁻¹' Iic ((1 : ℝ) / 2)) (isClosed_Iic.preimage continuous_morseFunction) ?_ ?_
  · intro y hy hcrit
    obtain ⟨k, rfl⟩ := critical_label hcrit
    change F (trineShearMorsePoint k) ≤ (1 : ℝ) / 2 at hy
    rw [trineShearMorsePoint_value] at hy
    have hk : k = 0 := by fin_cases k <;> norm_num at hy; rfl
    rw [hk]
  · intro t ht
    change F (Φ t x) ≤ (1 : ℝ) / 2
    simpa only [Flow.map_zero_apply, hx] using trineAdaptiveField_adapted.antitone_flow x ht

private theorem midpoint_unstable_one {x : TrineLevel} (hx : F x = (1 : ℝ) / 2)
    (hupper : ∀ t : ℝ, F (Φ t x) ≤ 1) : x ∈ (Φ).unstableSet p₁ := by
  apply trineAdaptiveField_adapted.mem_unstableSet_of_forall_mem trineShearMorseFunction_isMorse
    (K := F ⁻¹' Icc ((1 : ℝ) / 2) 1) (isClosed_Icc.preimage continuous_morseFunction) ?_ ?_
  · intro y hy hcrit
    obtain ⟨k, rfl⟩ := critical_label hcrit
    change (1 : ℝ) / 2 ≤ F (trineShearMorsePoint k) ∧ F (trineShearMorsePoint k) ≤ 1 at hy
    rw [trineShearMorsePoint_value] at hy
    have hk : k = 1 := by fin_cases k <;> norm_num at hy; rfl
    rw [hk]
  · intro t ht
    change (1 : ℝ) / 2 ≤ F (Φ t x) ∧ F (Φ t x) ≤ 1
    refine ⟨?_, hupper t⟩
    simpa only [Flow.map_zero_apply, hx] using trineAdaptiveField_adapted.antitone_flow x ht

/-- When actual minimum-bound rays approach the stable cell of index one, their
midpoint cuts escape to infinite time. A subsequence of those cuts lands on the
actual index-one-to-minimum trajectory slice, with shifted convergence. -/
theorem adaptive_midpoint_break_subseq (y : ℕ → TrineLevel) {p : TrineLevel}
    (hlim : Tendsto y atTop (𝓝 p)) (hstable : p ∈ (Φ).stableSet p₁)
    (hmin : ∀ n, y n ∈ (Φ).stableSet p₀) (habove : ∀ n, (1 : ℝ) / 2 < F (y n)) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ) (z : trineAdaptiveField_adapted.morseTrajectorySlice p₁ p₀),
      StrictMono σ ∧ Tendsto τ atTop atTop ∧
      (∀ n, F (Φ (τ n) (y (σ n))) = (1 : ℝ) / 2) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (y (σ n))) atTop (𝓝 (Φ t z.val)) := by
  choose T hnonneg hT using fun n ↦ exists_midpoint (hmin n) (habove n)
  have ht : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro A
    have hA : (1 : ℝ) / 2 < F (Φ A p) := (by norm_num : (1 : ℝ) / 2 < 1).trans_le
      (value_ge_one_of_stable_one hstable A)
    have hval : Tendsto (fun n ↦ F (Φ A (y n))) atTop (𝓝 (F (Φ A p))) :=
      (continuous_morseValueAt A).continuousAt.tendsto.comp hlim
    filter_upwards [hval.eventually (lt_mem_nhds hA)] with n hn
    refine (lt_of_not_ge fun htA ↦ hn.not_ge ?_).le
    have hanti := trineAdaptiveField_adapted.antitone_flow (y n) htA
    change F (Φ A (y n)) ≤ F (Φ (T n) (y n)) at hanti
    rwa [hT n] at hanti
  obtain ⟨z, σ, hσ, hz⟩ := CompactSpace.tendsto_subseq (fun n ↦ Φ (T n) (y n))
  have hMid : F z = (1 : ℝ) / 2 := by
    have hzF : Tendsto (fun n ↦ F (Φ (T (σ n)) (y (σ n)))) atTop (𝓝 (F z)) :=
      continuous_morseFunction.continuousAt.tendsto.comp hz
    rw [show (fun n ↦ F (Φ (T (σ n)) (y (σ n)))) = fun _ : ℕ ↦ (1 : ℝ) / 2 from
      funext fun n ↦ hT (σ n)] at hzF
    exact tendsto_nhds_unique hzF tendsto_const_nhds
  have hshift (t : ℝ) : Tendsto (fun n ↦ Φ (T (σ n) + t) (y (σ n))) atTop (𝓝 (Φ t z)) := by
    apply (((Φ).continuous_toFun t).continuousAt.tendsto.comp hz).congr
    intro n
    change Φ t (Φ (T (σ n)) (y (σ n))) = _
    rw [← Flow.map_add, add_comm]
  have hbounded (t S : ℝ) : F (Φ t z) ≤ F (Φ S p) := by
    apply le_of_tendsto_of_tendsto
      (continuous_morseFunction.continuousAt.tendsto.comp (hshift t))
      ((continuous_morseValueAt S).continuousAt.tendsto.comp (hlim.comp hσ.tendsto_atTop))
    filter_upwards [Filter.tendsto_atTop.1 (ht.comp hσ.tendsto_atTop) (S - t)] with n hn
    change S - t ≤ T (σ n) at hn
    exact trineAdaptiveField_adapted.antitone_flow (y (σ n)) (by linarith)
  have hpF : Tendsto (fun t : ℝ ↦ F (Φ t p)) atTop (𝓝 1) := by
    simpa only [trineShearMorsePoint_value, Fin.val_one, Nat.cast_one, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hstable)
  have hupper (t : ℝ) : F (Φ t z) ≤ 1 := ge_of_tendsto hpF (Eventually.of_forall (hbounded t))
  have hSlice : z ∈ trineAdaptiveField_adapted.morseTrajectorySlice p₁ p₀ := by
    apply trineAdaptiveField_adapted.mem_morseTrajectorySlice.2
    refine ⟨midpoint_unstable_one hMid hupper, midpoint_stable_minimum hMid, ?_⟩
    rw [hMid, trineShearMorsePoint_value, trineShearMorsePoint_value]
    norm_num
  exact ⟨σ, T ∘ σ, ⟨z, hSlice⟩, hσ, ht.comp hσ.tendsto_atTop, fun n ↦ hT (σ n), hshift⟩

/-- Phase approach to the antipodal mark produces both actual kinds of
ray convergence. The unshifted ray has its degree-one limit and the
shifted ray has the actual outgoing complete trajectory. -/
theorem adaptive_antipodal_phase_subseq (i : Fin 3) (w : ℕ → MinimumPhase)
    (hw : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ) (z : trineAdaptiveField_adapted.morseTrajectorySlice p₁ p₀),
      StrictMono σ ∧ Tendsto τ atTop atTop ∧
      (∀ n, F (Φ (τ n) (Incidence.axialBoundary i (w (σ n)).val)) = (1 : ℝ) / 2) ∧
      Tendsto (fun n ↦ adaptiveRay (Ici (0 : ℝ)) (Incidence.axialBoundary i (w (σ n)).val)) atTop
        (𝓝 (adaptiveRay (Ici 0) (Incidence.axialBoundary i (-1)))) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (Incidence.axialBoundary i (w (σ n)).val)) atTop
        (𝓝 (Φ t z.val)) := by
  let y (n : ℕ) := Incidence.axialBoundary i (w n).val
  have hY : Tendsto y atTop (𝓝 (Incidence.axialBoundary i (-1))) :=
    (continuous_axialBoundary i).continuousAt.tendsto.comp hw
  have ha : (1 : ℝ) / 2 < F (Incidence.axialBoundary i (-1)) :=
    (by norm_num : (1 : ℝ) / 2 < 1).trans_le (by
      simpa only [Flow.map_zero_apply] using value_ge_one_of_stable_one (stable_antipodal_phase i) 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((continuous_morseFunction.continuousAt.tendsto.comp hY).eventually (lt_mem_nhds ha))
  let shift (n : ℕ) := N + n
  have hm : StrictMono shift := fun _ _ h ↦ Nat.add_lt_add_left h N
  obtain ⟨σ, τ, z, hσ, hτ, hc, hg⟩ := adaptive_midpoint_break_subseq (y ∘ shift)
    (hY.comp hm.tendsto_atTop) (stable_antipodal_phase i)
    (fun n ↦ stable_minimum_phase i (w (shift n))) (fun n ↦ hN (shift n) (Nat.le_add_right N n))
  have hmono : StrictMono (shift ∘ σ) := hm.comp hσ
  exact ⟨shift ∘ σ, τ, z, hmono, hτ, hc, phase_input_tendsto i (w ∘ shift ∘ σ)
    (hw.comp hmono.tendsto_atTop), hg⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
