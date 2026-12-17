module

public import JainFirst.Floer.CompactLengthShiftCore
public import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval

/-!
# Comparison clocks on a translated level with two physical cuts

Keep the original longitudinal shift on the whole thick body. On either
tail, interpolate within the prescribed original-source neck segment.
The clocks match continuously at their real physical cut slices.
-/

@[expose] public noncomputable section

open Metric Set
open scoped unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "CI" => ChordInterval

private def shoulderClock (a b : CI) (l r : ℝ) (s : CI) : CI :=
  Icc.convexComb a b (chordParameter (((s : ℝ) - l) / (r - l)))

private theorem continuous_shoulderClock (a b : CI) (l r : ℝ) :
    Continuous (shoulderClock a b l r) := by
  exact (Icc.continuous_convexComb a b).comp
    (continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _))

private theorem shoulderClock_left (a b : CI) (l r : CI) :
    shoulderClock a b l r l = a := by
  have h : chordParameter 0 = 0 := projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)
  unfold shoulderClock
  rw [sub_self, zero_div, h]
  exact Icc.convexComb_zero _ _

private theorem shoulderClock_right (a b : CI) {l r : CI} (h : l < r) :
    shoulderClock a b l r r = b := by
  have h₁ : chordParameter 1 = 1 := projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)
  have hne : (r : ℝ) - (l : ℝ) ≠ 0 := (sub_pos.mpr (show (l : ℝ) < r from h)).ne'
  unfold shoulderClock
  rw [div_self hne, h₁]
  exact Icc.convexComb_one _ _

private theorem shoulderClock_mem (a b : CI) (hab : a ≤ b) (l r : ℝ) (s : CI) :
    shoulderClock a b l r s ∈ Icc a b :=
  ⟨Icc.le_convexComb hab _, Icc.convexComb_le hab _⟩

/-- The continuous clock equals the level translation on its closed thick
body; the two tails stay inside their actual assigned source intervals. -/
theorem exists_pieceClock (shift : C(CI, CI)) {a b l r : CI}
    (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (ha : a ≤ shift l) (hb : shift r ≤ b) :
    ∃ q : Path a b, (∀ s ∈ Icc l r, q s = shift s) ∧
      (∀ s ≤ l, q s ∈ Icc a (shift l)) ∧ ∀ s ≥ r, q s ∈ Icc (shift r) b := by
  let left := shoulderClock a (shift l) 0 l
  let right := shoulderClock (shift r) b r 1
  let tail (s : CI) := if r ≤ s then right s else shift s
  have htail : Continuous tail := (continuous_shoulderClock _ _ _ _).if_le shift.continuous
    continuous_const continuous_id (fun _ hs ↦ hs ▸ shoulderClock_left (shift r) b r 1)
  let q (s : CI) := if s ≤ l then left s else tail s
  have hq : Continuous q := (continuous_shoulderClock _ _ _ _).if_le htail
    continuous_id continuous_const (fun s hs ↦ by
      subst s
      change left l = if r ≤ l then right l else shift l
      rw [ite_eq_right hlr.not_ge]
      exact shoulderClock_right a (shift l) hl)
  have hq₀ : q 0 = a := by
    change (if (0 : CI) ≤ l then left 0 else tail 0) = _
    rw [ite_eq_left hl.le]
    exact shoulderClock_left a (shift l) 0 l
  have hq₁ : q 1 = b := by
    change (if (1 : CI) ≤ l then left 1 else tail 1) = _
    rw [ite_eq_right (hlr.trans hr).not_ge]
    change (if r ≤ (1 : CI) then right 1 else shift 1) = _
    rw [ite_eq_left hr.le]
    exact shoulderClock_right (shift r) b hr
  refine ⟨⟨⟨q, hq⟩, hq₀, hq₁⟩, ?_, ?_, ?_⟩
  · intro s hs
    change q s = shift s
    rcases hs.1.eq_or_lt with he | ho
    · subst s
      change (if l ≤ l then left l else tail l) = _
      rw [ite_eq_left le_rfl]
      exact shoulderClock_right a (shift l) hl
    change (if s ≤ l then left s else tail s) = _
    rw [ite_eq_right ho.not_ge]
    rcases hs.2.eq_or_lt with he | ho'
    · subst s
      change (if r ≤ r then right r else shift r) = _
      rw [ite_eq_left le_rfl]
      exact shoulderClock_left (shift r) b r 1
    exact ite_eq_right ho'.not_ge
  · intro s hs
    change (if s ≤ l then left s else tail s) ∈ _
    rw [ite_eq_left hs]
    exact shoulderClock_mem a (shift l) ha 0 l s
  · intro s hs
    change (if s ≤ l then left s else tail s) ∈ _
    rw [ite_eq_right (hlr.trans_le hs).not_ge]
    change (if r ≤ s then right s else shift s) ∈ _
    rw [ite_eq_left hs]
    exact shoulderClock_mem (shift r) b hb r 1 s

/-- Control both entire tails and the thick body, hence the whole square
parameterized by the genuine common-endpoint clock. -/
theorem exists_comparison_pieceClock {M : Type} [MetricSpace M]
    (w u : C(CI × CI, M)) (shift : C(CI, CI))
    {a b l r : CI} (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (ha : a ≤ shift l) (hb : shift r ≤ b)
    (g₀ g₁ : C(CI, M)) {ε : ℝ}
    (hBody : ∀ s ∈ Icc l r, ∀ t, dist (w (shift s, t)) (u (s, t)) < ε)
    (hLeft : ∀ s ∈ Icc a (shift l), ∀ t, dist (w (s, t)) (g₀ t) < ε / 2)
    (hRight : ∀ s ∈ Icc (shift r) b, ∀ t, dist (w (s, t)) (g₁ t) < ε / 2)
    (hTailL : ∀ s ≤ l, ∀ t, dist (u (s, t)) (g₀ t) < ε / 2)
    (hTailR : ∀ s ≥ r, ∀ t, dist (u (s, t)) (g₁ t) < ε / 2) :
    ∃ q : Path a b, ∀ s t, dist (w (q s, t)) (u (s, t)) < ε := by
  obtain ⟨q, hq, hL, hR⟩ := exists_pieceClock shift hl hlr hr ha hb
  refine ⟨q, fun s t ↦ ?_⟩
  by_cases hs : s ≤ l
  · refine (dist_triangle _ (g₀ t) _).trans_lt ?_
    rw [dist_comm (g₀ t)]
    linarith only [hLeft _ (hL s hs) t, hTailL s hs t]
  by_cases hs' : r ≤ s
  · refine (dist_triangle _ (g₁ t) _).trans_lt ?_
    rw [dist_comm (g₁ t)]
    linarith only [hRight _ (hR s hs') t, hTailR s hs' t]
  have h : s ∈ Icc l r := ⟨le_of_not_ge hs, le_of_not_ge hs'⟩
  rw [hq s h]
  exact hBody s h t

end JainFirst.Floer
