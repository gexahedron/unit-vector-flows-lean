module

public import JainFirst.Floer.StripDomain
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval

/-!
# A longitudinal comparison clock for two-level breaking

Follow the two translated level clocks on their prescribed exterior
windows. On the intervening neck, interpolate monotonically between the
actual cut values. Uniform proximity to the matching chord on that whole
neck, and on the limiting tails, controls the resulting compact square.
-/

@[expose] public noncomputable section

open Metric Set
open scoped unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

private def leftClock (l : C(CI, CI)) (a c : CI) (s : CI) : CI :=
  Icc.convexComb (l (min s a)) c (chordParameter (((s : ℝ) - a) / (1 - (a : ℝ))))

private def rightClock (r : C(CI, CI)) (b c : CI) (s : CI) : CI :=
  Icc.convexComb c (r (max s b)) (chordParameter ((s : ℝ) / b))

private theorem leftClock_continuous (l : C(CI, CI)) (a c : CI) : Continuous (leftClock l a c) := by
  have h₀ : Continuous (fun s : CI ↦ l (min s a)) := l.continuous.comp
    (continuous_id.min continuous_const)
  have h₁ : Continuous (fun s : CI ↦ chordParameter (((s : ℝ) - a) / (1 - (a : ℝ)))) :=
    continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
  exact Icc.continuous_convexComb_prod.comp (h₀.prodMk (continuous_const.prodMk h₁))

private theorem rightClock_continuous (r : C(CI, CI)) (b c : CI) : Continuous (rightClock r b c) := by
  have h₀ : Continuous (fun s : CI ↦ r (max s b)) := r.continuous.comp
    (continuous_id.max continuous_const)
  have h₁ : Continuous (fun s : CI ↦ chordParameter ((s : ℝ) / b)) :=
    continuous_projIcc.comp (continuous_subtype_val.div_const _)
  exact Icc.continuous_convexComb_prod.comp (continuous_const.prodMk (h₀.prodMk h₁))

private theorem leftClock_eq_of_le (l : C(CI, CI)) {a c s : CI} (ha : a < 1) (hs : s ≤ a) :
    leftClock l a c s = l s := by
  have ha' : 0 < 1 - (a : ℝ) := sub_pos.mpr ha
  have hs' : (s : ℝ) - a ≤ 0 := sub_nonpos.mpr hs
  have h : chordParameter (((s : ℝ) - a) / (1 - (a : ℝ))) = 0 :=
    projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg hs' ha'.le)
  rw [leftClock, min_eq_left hs, h]
  exact Icc.convexComb_zero _ _

private theorem rightClock_eq_of_le (r : C(CI, CI)) {b c s : CI} (hb : 0 < b) (hs : b ≤ s) :
    rightClock r b c s = r s := by
  have hb' : (0 : ℝ) < (b : ℝ) := hb
  have hs' : (1 : ℝ) ≤ (s : ℝ) / b := (le_div_iff₀ hb').2 (by simpa using hs)
  have h : chordParameter ((s : ℝ) / b) = 1 := projIcc_of_right_le zero_le_one hs'
  rw [rightClock, max_eq_left hs, h]
  exact Icc.convexComb_one _ _

private theorem leftClock_finish (l : C(CI, CI)) {a c : CI} (ha : a < 1) : leftClock l a c 1 = c := by
  have ha' : 1 - (a : ℝ) ≠ 0 := (sub_pos.mpr (show (a : ℝ) < 1 from ha)).ne'
  have h : chordParameter 1 = 1 := projIcc_of_right_le zero_le_one le_rfl
  unfold leftClock
  rw [Icc.coe_one, div_self ha', h]
  exact Icc.convexComb_one _ _

private theorem rightClock_start (r : C(CI, CI)) (b c : CI) : rightClock r b c 0 = c := by
  have h : chordParameter 0 = 0 := projIcc_of_le_left zero_le_one le_rfl
  unfold rightClock
  rw [Icc.coe_zero, zero_div, h]
  exact Icc.convexComb_zero _ _

private theorem leftClock_neck (l : C(CI, CI)) {a c s : CI}
    (ha : a ≤ s) (hcut : l a ≤ c) : leftClock l a c s ∈ Icc (l a) c := by
  rw [leftClock, min_eq_right ha]
  exact ⟨Icc.le_convexComb hcut _, Icc.convexComb_le hcut _⟩

private theorem rightClock_neck (r : C(CI, CI)) {b c s : CI}
    (hb : s ≤ b) (hcut : c ≤ r b) : rightClock r b c s ∈ Icc c (r b) := by
  rw [rightClock, max_eq_right hb]
  exact ⟨Icc.le_convexComb hcut _, Icc.convexComb_le hcut _⟩

variable {M : Type} [MetricSpace M]

/-- The stitched clock controls the entire reparametrized compact square,
including the seam. The inputs are metric controls on the two exterior
level regions, the whole intervening neck, and the two tails of the limiting
levels. There is no assumption involving an integral class or a coefficient. -/
theorem exists_squareLengthReparam_close_of_two_level_controls
    (w : C(Square, M)) {output middle input : C(CI, M)}
    (u : Path output middle) (v : Path middle input)
    (l r : C(CI, CI)) (hl : l 0 = 0) (hr : r 1 = 1) {a b c : CI}
    (ha : a < 1) (hb : 0 < b) (hc₀ : l a ≤ c) (hc₁ : c ≤ r b)
    {ε : ℝ} (hε : 0 < ε)
    (hleft : ∀ s ≤ a, ∀ t, dist (w (l s, t)) (u s t) < ε)
    (hright : ∀ s ≥ b, ∀ t, dist (w (r s, t)) (v s t) < ε)
    (hneck : ∀ s ∈ Icc (l a) (r b), ∀ t, dist (w (s, t)) (middle t) < ε / 2)
    (hleftTail : ∀ s ≥ a, ∀ t, dist (u s t) (middle t) < ε / 2)
    (hrightTail : ∀ s ≤ b, ∀ t, dist (v s t) (middle t) < ε / 2) :
    ∃ (q : C(CI, CI)), q 0 = 0 ∧ q 1 = 1 ∧
      dist (w.comp (q.prodMap (ContinuousMap.id CI))) (u.trans v).toContinuousMap.uncurry < ε := by
  have ha₀ : (0 : CI) ≤ a := a.property.1
  have hb₁ : b ≤ (1 : CI) := b.property.2
  let lp : Path (0 : CI) c :=
    { toFun := leftClock l a c
      continuous_toFun := leftClock_continuous l a c
      source' := (leftClock_eq_of_le l ha ha₀).trans hl
      target' := leftClock_finish l ha }
  let rp : Path c (1 : CI) :=
    { toFun := rightClock r b c
      continuous_toFun := rightClock_continuous r b c
      source' := rightClock_start r b c
      target' := (rightClock_eq_of_le r hb hb₁).trans hr }
  let q := lp.trans rp
  refine ⟨q.toContinuousMap, q.source, q.target, (ContinuousMap.dist_lt_iff hε).2 ?_⟩
  have hlp (s t : CI) : dist (w (lp s, t)) (u s t) < ε := by
    change dist (w (leftClock l a c s, t)) (u s t) < ε
    rcases le_total s a with hs | hs
    · rw [leftClock_eq_of_le l ha hs]
      exact hleft s hs t
    · have hmem := leftClock_neck l hs hc₀
      have hd := hneck _ ⟨hmem.1, hmem.2.trans hc₁⟩ t
      have ht := hleftTail s hs t
      rw [dist_comm (u s t)] at ht
      exact (dist_triangle _ (middle t) _).trans_lt (by linarith)
  have hrp (s t : CI) : dist (w (rp s, t)) (v s t) < ε := by
    change dist (w (rightClock r b c s, t)) (v s t) < ε
    rcases le_total b s with hs | hs
    · rw [rightClock_eq_of_le r hb hs]
      exact hright s hs t
    · have hmem := rightClock_neck r hs hc₁
      have hd := hneck _ ⟨hc₀.trans hmem.1, hmem.2⟩ t
      have ht := hrightTail s hs t
      rw [dist_comm (v s t)] at ht
      exact (dist_triangle _ (middle t) _).trans_lt (by linarith)
  rintro ⟨s, t⟩
  change dist (w ((lp.trans rp) s, t)) (((u.trans v) s) t) < ε
  simp only [Path.trans_apply]
  split_ifs
  · exact hlp _ _
  · exact hrp _ _

end JainFirst.Floer
