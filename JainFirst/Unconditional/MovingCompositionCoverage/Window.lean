module

public import JainFirst.Unconditional.MovingEndInverse.MovingFatou
public import JainFirst.Unconditional.MovingHomotopyLevels.Energy

/-! A density limit on a translating window gives an eventual lower
bound for all of its captured energy in the original equation. -/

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

theorem lower_window
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (c : ℕ → ℝ) {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip)
    {e : R2 → ℝ}
    (hlim : ∀ q ∈ openStrip,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (c n,0))) atTop (𝓝 (e q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ q in W, e q) - ε ≤
        ∫ q in shiftedContinuationWindow (c n) W, continuationDensity (D n) (u n).map q := by
  let a := ∫ q in W, e q
  let m (n : ℕ) := ∫ q in shiftedContinuationWindow (c n) W,
    continuationDensity (D n) (u n).map q
  by_cases hh : a - ε ≤ 0
  · refine Eventually.of_forall fun n ↦ hh.trans ?_
    apply integral_nonneg_of_ae
    refine (ae_restrict_iff' (shiftedContinuationWindow_measurable (c n) hW)).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip
      (shiftedContinuationWindow_subset_closedStrip (c n) hWS)] with q hq hqW
    exact (u n).density_nonneg (hq hqW)
  have ha : 0 < a := by linarith
  have h₁ : ENNReal.ofReal (a - ε) < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff ha).2 (sub_lt_self _ hε)
  have h₂ : ENNReal.ofReal a ≤ liminf (fun n ↦ ENNReal.ofReal (m n)) atTop := by
    refine (moving_window_fatou u c hW hWS (e := e) ?_ hB).2.2
    apply (ae_restrict_iff' hW).2
    filter_upwards [closedStrip_ae_le_openStrip hWS] with q hq hqW
    exact hlim q (hq hqW)
  exact (eventually_lt_of_lt_liminf (h₁.trans_le h₂)).mono fun n hn ↦
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_ge hh)).1 hn).le

end JainFirst.Unconditional.MovingCompositionCoverage
