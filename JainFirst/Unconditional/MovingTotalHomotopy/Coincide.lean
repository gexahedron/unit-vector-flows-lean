module
public import JainFirst.Unconditional.MovingTotalHomotopy.Shape
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Coincident sequences of gluing points give the same physical end. -/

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

variable {Z : Type} {τ : Z → ℝ} {p : Z → C(ChordInterval × ChordInterval,M)}
  {g g' : ℝ → Z}


private theorem same_pair {x y : C(Square,M)}
    (h : Matches τ p g (.pair u v)) (h' : Matches τ p g' (.pair x y))
    {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (he : g ∘ s = g' ∘ t) : u = x ∧ v = y := by
  rw [Matches] at h h'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, s n = t n from by
    filter_upwards [hs.eventually h.1,ht.eventually h'.1] with n hn hm
    exact hn.symm.trans ((congrArg τ (congrFun he n)).trans hm))
  let a (n : ℕ) := s (n+N)
  have ha : Tendsto a atTop atTop := hs.comp (tendsto_add_atTop_nat N)
  have hh : (p ∘ g) ∘ a = (p ∘ g') ∘ a := by
    funext n
    exact congrArg p ((congrFun he (n+N)).trans
      (congrArg g' (hN _ (Nat.le_add_left N n)).symm))
  obtain ⟨hu,hv⟩ := h.2.readings pair_gap ha
  obtain ⟨hx,hy⟩ := h'.2.readings pair_gap ha
  rw [hh] at hu hv
  exact ⟨unique_reading hu hx,unique_reading hv hy⟩

theorem Matches.compare {k k' : Shape M} (h : Matches τ p g k) (h' : Matches τ p g' k')
    {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (he : g ∘ s = g' ∘ t) : SameEnd k k' := by
  have hh : (τ ∘ g) ∘ s = (τ ∘ g') ∘ t := congrArg (fun q ↦ τ ∘ q) he
  have transfer {f : Filter ℝ} (h₁ : Tendsto (τ ∘ g) atTop f) :
      Tendsto ((τ ∘ g') ∘ t) atTop f := hh ▸ h₁.comp hs
  cases k with
  | face =>
    rw [Matches] at h
    cases k' with
    | face => trivial
    | pair x y =>
      rw [Matches] at h'
      exact not_tendsto_nhds_of_tendsto_atTop ((pair_time h'.1).comp ht) _ (transfer h)
    | broken b a x y =>
      rw [Matches] at h'
      exact h'.1.ne (tendsto_nhds_unique (transfer h) (h'.2.1.comp ht))
  | pair u v =>
    cases k' with
    | face =>
      rw [Matches] at h
      rw [Matches] at h'
      exact not_tendsto_nhds_of_tendsto_atTop (transfer (pair_time h.1)) _ (h'.comp ht)
    | pair x y => exact same_pair h h' hs ht he
    | broken b a x y =>
      rw [Matches] at h
      rw [Matches] at h'
      exact not_tendsto_nhds_of_tendsto_atTop (transfer (pair_time h.1)) _ (h'.2.1.comp ht)
  | broken b a u v =>
    rw [Matches] at h
    cases k' with
    | face =>
      rw [Matches] at h'
      exact h.1.ne (tendsto_nhds_unique (h'.comp ht) (transfer h.2.1))
    | pair x y =>
      rw [Matches] at h'
      exact not_tendsto_nhds_of_tendsto_atTop ((pair_time h'.1).comp ht) _ (transfer h.2.1)
    | broken b' a' x y =>
      rw [Matches] at h'
      have hm : (p ∘ g) ∘ s = (p ∘ g') ∘ t := congrArg (fun q ↦ p ∘ q) he
      obtain ⟨hx,hb,B,hB⟩ := h.2.2.1.compare h'.2.2.1 h'.2.2.2 hs ht hm
      have hv := (h.2.2.1.readings hs).2
      rw [hm] at hv
      exact ⟨hb,tendsto_nhds_unique (transfer h.2.1) (h'.2.1.comp ht),hx,
        _,signCentre b ∘ s,signCentre b' ∘ t,B,hB,hv,(h'.2.2.1.readings ht).2⟩

end JainFirst.Unconditional.MovingTotalHomotopy
