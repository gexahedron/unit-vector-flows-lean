module
public import JainFirst.Unconditional.MovingTotalHomotopy.Locate
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! A broken tail has a central reading and one uniquely located escaping reading. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Native.BlockG2

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {M : Type} [MetricSpace M]
variable {u v : C(ChordInterval × ChordInterval,M)}
  {c : ℝ → C(ChordInterval × ChordInterval,M)} {l r : ℝ → ℝ}


open JainFirst.Unconditional.ContinuationLimitUniqueness

def signCentre (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def Follows (c : ℝ → C(Square,M)) (b : Bool) (w v : C(Square,M)) : Prop :=
  if b then Tracks w v c (fun _ ↦ 0) id else Tracks v w c (fun x ↦ -x) (fun _ ↦ 0)

def Moves (v : C(Square,M)) : Prop :=
  ∃ (s s' : ℝ) (t : ChordInterval), v (stripParameter s,t) ≠ v (stripParameter s',t)

theorem centre_infinity (b : Bool) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (signCentre b ∘ s) atTop atBot ∨ Tendsto (signCentre b ∘ s) atTop atTop := by
  cases b
  · exact .inl (tendsto_neg_atTop_atBot.comp hs)
  exact .inr hs

theorem Follows.readings {b : Bool} (h : Follows c b u v)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    CompactReading (c ∘ s) (fun _ ↦ 0) u ∧ CompactReading (c ∘ s) (signCentre b ∘ s) v := by
  cases b
  · change Tracks v u c (fun x ↦ -x) (fun _ ↦ 0) at h
    exact (h.readings (by simp only [zero_sub,neg_neg]; exact tendsto_id) hs).symm
  change Tracks u v c (fun _ ↦ 0) id at h
  exact h.readings (by simp only [id_eq,sub_zero]; exact tendsto_id) hs

theorem Follows.locate {b : Bool} (h : Follows c b u v)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {w : C(Square,M)} {a : ℕ → ℝ}
    (ha : Tendsto a atTop atBot ∨ Tendsto a atTop atTop)
    (hw : CompactReading (c ∘ s) a w) (hn : Moves w) :
    ∃ B : ℝ, ∃ᶠ n in atTop, |a n - signCentre b (s n)| ≤ B := by
  have far (B : ℝ) (hB : ∃ᶠ n in atTop, |a n - 0| ≤ B) : False := by
    have hh : ∀ᶠ n in atTop, B < |a n - 0| := by
      rcases ha with ha|ha
      · filter_upwards [ha.eventually (eventually_lt_atBot (-B))] with n hn
        exact lt_abs.2 (.inr (by linarith))
      filter_upwards [ha.eventually (eventually_gt_atTop B)] with n hn
      exact lt_abs.2 (.inl (by linarith))
    obtain ⟨_,h₁,h₂⟩ := (hB.and_eventually hh).exists
    exact h₁.not_gt h₂
  cases b
  · change Tracks v u c (fun x ↦ -x) (fun _ ↦ 0) at h
    obtain ⟨B,hB⟩ := h.locate hs hw hn
    exact ⟨B,hB.resolve_right (far B)⟩
  change Tracks u v c (fun _ ↦ 0) id at h
  obtain ⟨B,hB⟩ := h.locate hs hw hn
  exact ⟨B,hB.resolve_left (far B)⟩

theorem Follows.compare {b b' : Bool} {u' v' : C(Square,M)} {c' : ℝ → C(Square,M)}
    (h : Follows c b u v) (h' : Follows c' b' u' v') (hn : Moves v')
    {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (he : c ∘ s = c' ∘ t) :
    u = u' ∧ b = b' ∧ ∃ B : ℝ,
      ∃ᶠ n in atTop, |signCentre b' (t n) - signCentre b (s n)| ≤ B := by
  have hu := (h.readings hs).1
  obtain ⟨hu',hv'⟩ := h'.readings ht
  rw [← he] at hu' hv'
  obtain ⟨B,hB⟩ := h.locate hs (centre_infinity b' ht) hv' hn
  refine ⟨unique_reading hu hu',?_,B,hB⟩
  by_contra hb
  obtain ⟨n,h1,h2,h3⟩ := (hB.and_eventually ((hs.eventually (eventually_gt_atTop B)).and
    (ht.eventually (eventually_gt_atTop 0)))).exists
  have hh := abs_le.1 h1
  cases b <;> cases b' <;> simp only [comp_apply,signCentre,Bool.false_eq_true,ite_true,ite_false] at hh
    <;> first | exact hb rfl | linarith

end JainFirst.Unconditional.MovingTotalHomotopy
