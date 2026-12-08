module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Thickening

/-! An interior neck lens retains fixed compact corridors avoiding any
finite set of old occupied coordinates. Derivative control is used only
on one such corridor, not summed over an annulus of diverging modulus. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- Two fixed clean points in an interior lens can be joined by a compact
connected corridor with a fixed positive margin from an arbitrary finite
set of already represented old bubble coordinates. -/
theorem exists_compact_interior_neck_bypass
    (F : Finset ℂ) {x y : ℂ} (hx : x ∉ F) (hy : y ∉ F) :
    ∃ S : Set ℂ, IsCompact S ∧ IsConnected S ∧ x ∈ S ∧ y ∈ S ∧
      ∃ r > 0, cthickening r S ⊆ (↑F : Set ℂ)ᶜ := by
  have hF : IsPathConnected ((↑F : Set ℂ)ᶜ) :=
    F.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
  obtain ⟨γ,hγ⟩ := hF.joinedIn x hx y hy
  let S := range γ
  have hS : IsCompact S := isCompact_range γ.continuous
  have hSub : S ⊆ (↑F : Set ℂ)ᶜ := by rintro _ ⟨t,rfl⟩; exact hγ t
  refine ⟨S,hS,isConnected_range γ.continuous,⟨0,by simp⟩,⟨1,by simp⟩,?_⟩
  exact hS.exists_cthickening_subset_open F.finite_toSet.isClosed.isOpen_compl hSub

/-- On a fixed connected compact corridor, eventual uniformly small
ambient derivatives on a positive thickening force any two endpoint
values together. The proof only glues local convex-ball estimates. -/
theorem tendsto_dist_zero_of_small_derivative_on_neck_corridor
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set ℂ} (hS : IsConnected S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    {r : ℝ} (hr : 0 < r)
    {f : ℕ → ℂ → W}
    (hDiff : ∀ᶠ n in atTop, ∀ z ∈ cthickening r S, DifferentiableAt ℝ (f n) z)
    (hSmall : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ cthickening r S, ‖fderiv ℝ (f n) z‖ ≤ η) :
    Tendsto (fun n ↦ dist (f n x) (f n y)) atTop (𝓝 0) := by
  let R (a b : ℂ) : Prop := Tendsto (fun n ↦ dist (f n a) (f n b)) atTop (𝓝 0)
  have hSymm (a b : ℂ) (h : R a b) : R b a := by
    simpa only [R,dist_comm] using h
  have hTrans (a b c : ℂ) (h₁ : R a b) (h₂ : R b c) : R a c := by
    change Tendsto (fun n ↦ dist (f n a) (f n c)) atTop (𝓝 0)
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle (f n a) (f n b) (f n c))
    simpa only [add_zero] using h₁.add h₂
  have hLocal (a : ℂ) (ha : a ∈ S) {b : ℂ} (hab : dist b a < r) : R a b := by
    change Tendsto (fun n ↦ dist (f n a) (f n b)) atTop (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro η hη
    have hCut := hSmall (η/(2*r)) (by positivity)
    filter_upwards [hDiff,hCut] with n hn hN
    have hBall : closedBall a r ⊆ cthickening r S := closedBall_subset_cthickening ha r
    have h := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hn z (hBall hz)) (fun z hz ↦ hN z (hBall hz))
      (mem_closedBall_self hr.le) (mem_closedBall.2 hab.le)
    have hrB : ‖b-a‖ ≤ r := by simpa only [dist_eq_norm] using hab.le
    have h₁ := h.trans (mul_le_mul_of_nonneg_left hrB (by positivity : 0 ≤ η/(2*r)))
    rw [show η/(2*r)*r = η/2 by field_simp [hr.ne']] at h₁
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm]
    exact h₁.trans_lt (half_lt_self hη)
  let T : Set S := {a | R x a}
  have hTo : IsOpen T := Metric.isOpen_iff.2 (by
    intro a ha
    refine ⟨r,hr,?_⟩
    intro b hb
    change R x b
    exact hTrans x a b ha (hLocal a a.2 (by simpa only [mem_ball,Subtype.dist_eq] using hb)))
  have hTc : IsOpen Tᶜ := Metric.isOpen_iff.2 (by
    intro a ha
    refine ⟨r,hr,?_⟩
    intro b hb hxb
    apply ha
    exact hTrans x b a hxb (hSymm a b (hLocal a a.2 (by simpa only [mem_ball,Subtype.dist_eq] using hb))))
  let _ : ConnectedSpace S := isConnected_iff_connectedSpace.1 hS
  have hxT : (⟨x,hx⟩ : S) ∈ T := by
    change Tendsto (fun n ↦ dist (f n x) (f n x)) atTop (𝓝 0)
    simpa only [dist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  have hUniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hTc,hTo⟩ ⟨⟨x,hx⟩,hxT⟩
  exact (show (⟨y,hy⟩ : S) ∈ T by rw [hUniv]; exact mem_univ _)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_interior_neck_bypass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_interior_neck_bypass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_dist_zero_of_small_derivative_on_neck_corridor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_dist_zero_of_small_derivative_on_neck_corridor
