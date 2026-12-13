module

public import JainFirst.Unconditional.MovingCompositionCoverage.Window

/-! No residual energy in any window escaping both translating levels. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingCompositionCoverage

open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.MovingHomotopyLevels

open JainFirst.Floer JainFirst.Unconditional.Extraction.SmallEnergy
open JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
  {input output : ℕ → C(ChordInterval, M)}


set_option maxHeartbeats 2400000

theorem no_residual_mass
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : Bool → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    {e : Bool → R2 → ℝ}
    (hi : ∀ i, IntegrableOn (e i) closedStrip)
    (hlim : ∀ i, ∀ q ∈ openStrip,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (a i n,0))) atTop (𝓝 (e i q)))
    (hEnergy : Tendsto (fun n ↦ (u n).energy) atTop
      (𝓝 ((∫ q in closedStrip, e false q) + (∫ q in closedStrip, e true q))))
    (b : ℕ → ℝ) (hb : ∀ i, Tendsto (fun n ↦ |b n - a i n|) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ q in disc, continuationDensity (D n) (u n).map (q + (b n,0))) < ε := by
  let total := (∫ q in closedStrip, e false q) + (∫ q in closedStrip, e true q)
  have hB : ∀ᶠ n in atTop, (u n).energy ≤ total + 1 :=
    (hEnergy.eventually (gt_mem_nhds (lt_add_one total))).mono fun _ hn ↦ hn.le
  have ht (i : Bool) : Tendsto (fun m ↦ ∫ q in continuationEnergyRectangle m, e i q)
      atTop (𝓝 (∫ q in closedStrip, e i q)) := by
    have hh := tendsto_setIntegral_of_monotone continuationEnergyRectangle_measurable
      continuationEnergyRectangle_mono (continuationEnergyRectangle_exhausts.symm ▸ hi i)
    simpa only [continuationEnergyRectangle_exhausts] using hh
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨m, hm⟩ := (((ht false).add (ht true)).eventually
    (lt_mem_nhds (sub_lt_self total hq))).exists
  obtain ⟨R, hR⟩ := disc_compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun q : R2 ↦ q.1) disc from continuous_fst.continuousOn)
  let A : Option Bool → ℕ → ℝ
    | none => b
    | some i => a i
  let W : Option Bool → Set R2
    | none => disc
    | some _ => continuationEnergyRectangle m
  let r : Option Bool → ℝ
    | none => R
    | some _ => (m : ℝ) + 1
  have hs (i j : Option Bool) (h : i ≠ j) :
      Tendsto (fun n ↦ |A i n - A j n|) atTop atTop := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hb _
    · rename_i i
      simpa only [A, abs_sub_comm] using hb i
    · exact hsep _ _ (fun hij ↦ h (congrArg some hij))
  have hM (i : Option Bool) : MeasurableSet (W i) := by
    cases i
    · exact disc_compact.measurableSet
    · exact continuationEnergyRectangle_measurable m
  have hW (i : Option Bool) : W i ⊆ closedStrip := by
    cases i
    · exact disc_strip
    · exact continuationEnergyRectangle_subset_closedStrip m
  have hrad (i : Option Bool) (q : R2) (hq : q ∈ W i) : |q.1| ≤ r i := by
    cases i
    · simpa only [Real.norm_eq_abs] using hR q hq
    · exact abs_le.2 hq.1
  have hL (i : Bool) := lower_window u (a i) (continuationEnergyRectangle_measurable m)
    (continuationEnergyRectangle_subset_closedStrip m) (hlim i) hB hq
  have hUpper := hEnergy.eventually (gt_mem_nhds (lt_add_of_pos_right total hq))
  filter_upwards [sum_moving_windows u A W r hM hW hrad hs, hL false, hL true, hUpper]
    with n hn h₀ h₁ hU
  simp only [Fintype.sum_option, Fintype.sum_bool, A, W] at hn
  rw [shiftedContinuationWindow_integral]
  linarith only [hn,hm,h₀,h₁,hU]

end JainFirst.Unconditional.MovingCompositionCoverage
