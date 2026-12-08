module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-! Squeeze an actual closed radius band to one level while retaining
the complete original transition interval and its two fixed exteriors. -/

@[expose] public section

open Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false

def controlledAnnulusRadius (c₀ c₁ r : ℝ) : ℝ :=
  min r c₀ + max 0 (r-c₁)

theorem continuous_controlledAnnulusRadius (c₀ c₁ : ℝ) :
    Continuous (controlledAnnulusRadius c₀ c₁) := by
  unfold controlledAnnulusRadius
  exact (continuous_id.min continuous_const).add
    (continuous_const.max (continuous_id.sub continuous_const))

theorem controlledAnnulusRadius_inner {c₀ c₁ r : ℝ} (hc : c₀ ≤ c₁) (hr : r ≤ c₀) :
    controlledAnnulusRadius c₀ c₁ r = r := by
  rw [controlledAnnulusRadius,min_eq_left hr,max_eq_left (sub_nonpos.mpr (hr.trans hc)),add_zero]

theorem controlledAnnulusRadius_mid {c₀ c₁ r : ℝ} (hr : r ∈ Icc c₀ c₁) :
    controlledAnnulusRadius c₀ c₁ r = c₀ := by
  rw [controlledAnnulusRadius,min_eq_right hr.1,max_eq_left (sub_nonpos.mpr hr.2),add_zero]

theorem controlledAnnulusRadius_outer {c₀ c₁ r : ℝ} (hc : c₀ ≤ c₁) (hr : c₁ ≤ r) :
    controlledAnnulusRadius c₀ c₁ r = r-c₁+c₀ := by
  rw [controlledAnnulusRadius,min_eq_right (hc.trans hr),max_eq_right (sub_nonneg.mpr hr),add_comm]

theorem controlledAnnulusRadius_region {a c₀ c₁ b r : ℝ}
    (ha : a < c₀) (hc : c₀ ≤ c₁) (hb : c₁ < b) :
    controlledAnnulusRadius c₀ c₁ r ∈ Icc a (b-c₁+c₀) ↔ r ∈ Icc a b := by
  have hB : c₀ < b-c₁+c₀ := by linarith
  by_cases hx : r ≤ c₀
  · rw [controlledAnnulusRadius_inner hc hx]
    exact ⟨fun ht ↦ ⟨ht.1,hx.trans (hc.trans hb.le)⟩,
      fun ht ↦ ⟨ht.1,hx.trans hB.le⟩⟩
  · have hx₀ := le_of_not_ge hx
    by_cases hy : r ≤ c₁
    · rw [controlledAnnulusRadius_mid ⟨hx₀,hy⟩]
      exact ⟨fun _ ↦ ⟨ha.le.trans hx₀,hy.trans hb.le⟩,
        fun _ ↦ ⟨ha.le,hB.le⟩⟩
    · rw [controlledAnnulusRadius_outer hc (le_of_not_ge hy)]
      constructor
      · intro h
        exact ⟨ha.le.trans hx₀,(by linarith [h.2])⟩
      · intro h
        exact ⟨by linarith [ha,(le_of_not_ge hy : c₁ ≤ r)],by linarith [h.2]⟩

theorem controlledAnnulusRadius_outside {a c₀ c₁ b r : ℝ}
    (ha : a < c₀) (hc : c₀ ≤ c₁) (hb : c₁ < b) (h : r ≤ a ∨ b ≤ r) :
    controlledAnnulusRadius c₀ c₁ r ≤ a ∨ b-c₁+c₀ ≤ controlledAnnulusRadius c₀ c₁ r := by
  rcases h with h|h
  · exact Or.inl ((controlledAnnulusRadius_inner hc (h.trans ha.le)).trans_le h)
  · refine Or.inr ?_
    rw [controlledAnnulusRadius_outer hc (hb.le.trans h)]
    linarith

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.controlledAnnulusRadius_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.controlledAnnulusRadius_region

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.controlledAnnulusRadius_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.controlledAnnulusRadius_outside
