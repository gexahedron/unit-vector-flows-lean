module

public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows

/-!
# The original long neck

The perturbation support is in the closed longitudinal interval [1/4,3/4].
Outside the centre one reads an original directed member on the whole
ball. Near this support, the unperturbed data are the middle strip data
throughout the ball, and one keeps the full perturbation on that ball.
-/

@[expose] public noncomputable section

open Bundle Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)

private theorem window_distance {z q : R2} {r : ℝ} (hr : r ≤ 1/4)
    (hq : q ∈ ball z r) : |q.1-z.1| < 1/4 := by
  have hd := mem_ball.1 hq
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hd
  exact hd.1.trans_le hr

theorem long_reading {T : ℝ} (hT : 3/2 ≤ T)
    (L : Set M) (z : R2) {r : ℝ} (hr : r ≤ 1/4) :
    Reads (selectedCompactRelativeData Qf Qr bf br T c) L z r
      (SmoothFamily.constant (Qf.family.data bf)) ∨
    Reads (selectedCompactRelativeData Qf Qr bf br T c) L z r
      (SmoothFamily.constant (Qr.family.data br)) ∨
    Reads (selectedCompactRelativeData Qf Qr bf br T c) L z r
      (middleFamily Qf c) := by
  have h1 : 1 ≤ T := by linarith
  have hbase (p : R2) (hp : p.1 ≤ 0 ∨ 1 ≤ p.1) :
      AgreesAt (selectedCompactRelativeData Qf Qr bf br T c)
        ((selectedCompactRoundTrip Qf Qr bf br).data T) p p := by
    apply relativeData_agreesAt_base
    rw [real_closure_sourceCore_eq]
    intro h
    rcases hp with hl | hr'
    · linarith [h.1.1]
    · linarith [h.1.2]
  by_cases hl : z.1 ≤ -(1/4)
  · left
    have hc : z-(-T,0)+(-T,0) = z := sub_add_cancel _ _
    apply reads_constant (Qf.family.exact_negative bf) (Qf.family.exact_positive bf)
      (z' := z-(-T,0)) (s := -T) hr
    refine ⟨hc,?_,fun _ _ ↦ rfl⟩
    intro q hq
    have hd := (abs_lt.1 (window_distance hr (sourceShift_mem_ball hc hq))).2
    have hq0 : (q+(-T,0)).1 ≤ 0 := by linarith
    refine (hbase _ (Or.inl hq0)).trans ?_
    have h := selectedCompactRoundTrip_forward Qf Qr bf br h1
      (s := q.1 + -T) (by change q.1 + -T ≤ 0 at hq0; linarith) q.2
    rw [show q.1 + -T + T = q.1 by linarith] at h
    rw [show q + (-T,0) = (q.1 + -T,q.2) by ext <;> simp]
    exact h
  by_cases hh : 5/4 ≤ z.1
  · right
    left
    have hc : z-(T,0)+(T,0) = z := sub_add_cancel _ _
    apply reads_constant (Qr.family.exact_negative br) (Qr.family.exact_positive br)
      (z' := z-(T,0)) (s := T) hr
    refine ⟨hc,?_,fun _ _ ↦ rfl⟩
    intro q hq
    have hd := (abs_lt.1 (window_distance hr (sourceShift_mem_ball hc hq))).1
    have hq1 : 1 ≤ (q+(T,0)).1 := by linarith
    refine (hbase _ (Or.inr hq1)).trans ?_
    have h := selectedCompactRoundTrip_reverse Qf Qr bf br h1
      (s := q.1+T) (by change 1 ≤ q.1+T at hq1; linarith) q.2
    rw [add_sub_cancel_right] at h
    rw [show q + (T,0) = (q.1+T,q.2) by ext <;> simp]
    exact h
  right
  right
  have hs : relativeScale T ∈ Icc (0 : ℝ) (3/2) :=
    ⟨relativeScale_nonneg T,(relativeScale_le_one (by linarith : 0 ≤ T)).trans (by norm_num)⟩
  refine ⟨relativeScale T,hs,z,0,abs_le.2 ⟨by linarith,by linarith⟩,
    by simp,?_,fun _ _ ↦ rfl⟩
  intro q hq
  have hd := abs_lt.1 (window_distance hr hq)
  rw [Prod.mk_zero_zero,add_zero]
  exact middleFamily_agrees Qf Qr bf br c h1
    (s := q.1) ⟨by linarith [hd.1],by linarith [hd.2]⟩ q.2

end JainFirst.Unconditional.CompactHomotopySmallEnergy
