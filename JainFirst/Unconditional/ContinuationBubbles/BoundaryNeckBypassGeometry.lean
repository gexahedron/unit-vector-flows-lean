module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShellGradient
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Convex

/-! A compact path in the closed half-plane can bypass any finite old
occupied set, including points on the actual real edge. Its relative
thickening stays clean. All derivative comparisons use the closed
half-plane within derivative, so neither endpoint is moved artificially
off the physical edge. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option maxHeartbeats 6000000

local notation "HP" => boundaryHalfPlane

/-- Join the literal signed half-plane endpoints without using the
forbidden real edge extensions or traversing any finite old point. -/
theorem exists_compact_boundary_neck_bypass
    (F : Finset ℂ) {x y : ℂ} (hx : x ∈ HP \ (↑F : Set ℂ)) (hy : y ∈ HP \ (↑F : Set ℂ)) :
    ∃ S : Set ℂ, IsCompact S ∧ IsConnected S ∧ S ⊆ HP ∧ x ∈ S ∧ y ∈ S ∧
      ∃ r > 0, HP ∩ cthickening r S ⊆ HP \ (↑F : Set ℂ) := by
  classical
  let U := HP \ (↑F : Set ℂ)
  have hFop : IsOpen ((↑F : Set ℂ)ᶜ) := F.finite_toSet.isClosed.isOpen_compl
  have hLift (z : ℂ) (hz : z ∈ U) : ∃ z' : ℂ, 0 < z'.im ∧ z' ∈ U ∧ JoinedIn U z z' := by
    obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 (hFop.mem_nhds hz.2)
    let z' := z + (((r/2 : ℝ) : ℂ) * Complex.I)
    have hi : 0 < z'.im := by
      dsimp [z']
      simp only [mul_im,ofReal_re,ofReal_im,I_im,I_re,mul_one,zero_mul,add_zero]
      exact add_pos_of_nonneg_of_pos hz.1 (half_pos hr)
    have hz' : z' ∈ ball z r := by
      rw [mem_ball,dist_eq_norm]
      dsimp [z']
      rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hSeg : segment ℝ z z' ⊆ U := by
      intro w hw
      exact ⟨(convex_halfSpace_im_ge 0).segment_subset hz.1 hi.le hw,
        hrB ((convex_ball z r).segment_subset (mem_ball_self hr) hz' hw)⟩
    exact ⟨z',hi,⟨hi.le,hrB hz'⟩,JoinedIn.of_segment_subset hSeg⟩
  obtain ⟨x',hxI,hx',hxx'⟩ := hLift x hx
  obtain ⟨y',hyI,hy',hyy'⟩ := hLift y hy
  let f (z : ℂ) : ℂ := ⟨z.re,Real.exp z.im⟩
  let g (z : ℂ) : ℂ := ⟨z.re,Real.log z.im⟩
  have hf : Continuous f :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_re.prodMk (Real.continuous_exp.comp continuous_im))
  have hgf (z : ℂ) : g (f z) = z := by
    apply Complex.ext <;> simp [f,g,Real.log_exp]
  have hfg (z : ℂ) (hz : 0 < z.im) : f (g z) = z := by
    apply Complex.ext <;> simp [f,g,Real.exp_log hz]
  let T := (F.filter fun z : ℂ ↦ 0 < z.im).image g
  have hNot (z : ℂ) (hz : z ∈ U) (hi : 0 < z.im) : g z ∉ T := by
    intro hh
    obtain ⟨w,hw,hEq⟩ := Finset.mem_image.1 hh
    have hW := Finset.mem_filter.1 hw
    have heq : w = z := by rw [← hfg w hW.2,← hfg z hi,hEq]
    exact hz.2 (heq ▸ hW.1)
  have hImage : f '' ((↑T : Set ℂ)ᶜ) ⊆ U := by
    rintro _ ⟨w,hw,rfl⟩
    have hpos : 0 < (f w).im := Real.exp_pos _
    refine ⟨hpos.le,?_⟩
    intro h
    exact hw (Finset.mem_image.2 ⟨f w,Finset.mem_filter.2 ⟨h,hpos⟩,hgf w⟩)
  have hPath : IsPathConnected ((↑T : Set ℂ)ᶜ) :=
    T.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
  have hMid := ((hPath.joinedIn (g x') (hNot x' hx' hxI) (g y') (hNot y' hy' hyI)).map hf.continuousOn).mono hImage
  rw [hfg x' hxI,hfg y' hyI] at hMid
  obtain ⟨γ,hγ⟩ := hxx'.trans (hMid.trans hyy'.symm)
  let S : Set ℂ := range γ
  have hS : IsCompact S := isCompact_range γ.continuous
  have hSub : S ⊆ U := by rintro _ ⟨t,rfl⟩; exact hγ t
  obtain ⟨r,hr,hClean⟩ := hS.exists_cthickening_subset_open hFop (fun z hz ↦ (hSub hz).2)
  exact ⟨S,hS,isConnected_range γ.continuous,fun z hz ↦ (hSub hz).1,⟨0,by simp⟩,⟨1,by simp⟩,
    r,hr,fun z hz ↦ ⟨hz.1,hClean hz.2⟩⟩

/-- Small canonical derivatives on a relative collar bring the actual
closed-edge endpoint values together. -/
theorem tendsto_dist_zero_of_small_within_derivative_on_boundary_corridor
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set ℂ} (hS : IsConnected S) (hSHP : S ⊆ HP) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    {r : ℝ} (hr : 0 < r) {f : ℕ → ℂ → W}
    (hDiff : ∀ᶠ n in atTop, ∀ z ∈ HP ∩ cthickening r S, DifferentiableWithinAt ℝ (f n) HP z)
    (hSmall : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ HP ∩ cthickening r S, ‖fderivWithin ℝ (f n) HP z‖ ≤ η) :
    Tendsto (fun n ↦ dist (f n x) (f n y)) atTop (𝓝 0) := by
  let R (a b : ℂ) : Prop := Tendsto (fun n ↦ dist (f n a) (f n b)) atTop (𝓝 0)
  have hSymm (a b : ℂ) (h : R a b) : R b a := by simpa only [R,dist_comm] using h
  have hTrans (a b c : ℂ) (h₁ : R a b) (h₂ : R b c) : R a c := by
    change Tendsto (fun n ↦ dist (f n a) (f n c)) atTop (𝓝 0)
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle (f n a) (f n b) (f n c))
    simpa only [add_zero] using h₁.add h₂
  have hLocal (a : ℂ) (ha : a ∈ S) {b : ℂ} (hb : b ∈ S) (hab : dist b a < r) : R a b := by
    change Tendsto (fun n ↦ dist (f n a) (f n b)) atTop (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hDiff,hSmall (η/(2*r)) (by positivity)] with n hn hN
    let Q := HP ∩ ball a r
    have hQ : Q ⊆ HP ∩ cthickening r S := inter_subset_inter_right _
      (ball_subset_closedBall.trans (closedBall_subset_cthickening ha r))
    have hC : Convex ℝ Q := (convex_halfSpace_im_ge 0).inter (convex_ball a r)
    have hD : DifferentiableOn ℝ (f n) Q := fun z hz ↦ (hn z (hQ hz)).mono inter_subset_left
    have hL (z : ℂ) (hz : z ∈ Q) : ‖fderivWithin ℝ (f n) Q z‖ ≤ η/(2*r) := by
      rw [show Q = HP ∩ ball a r from rfl,fderivWithin_inter (isOpen_ball.mem_nhds hz.2)]
      exact hN z (hQ hz)
    have hh := hC.norm_image_sub_le_of_norm_fderivWithin_le hD hL
      ⟨hSHP ha,mem_ball_self hr⟩ ⟨hSHP hb,mem_ball.2 hab⟩
    have hrB : ‖b-a‖ ≤ r := by simpa only [dist_eq_norm] using hab.le
    have h₁ := hh.trans (mul_le_mul_of_nonneg_left hrB (by positivity : 0 ≤ η/(2*r)))
    rw [show η/(2*r)*r = η/2 by field_simp [hr.ne']] at h₁
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm]
    exact h₁.trans_lt (half_lt_self hη)
  let T : Set S := {a | R x a}
  have hTo : IsOpen T := Metric.isOpen_iff.2 (by
    intro a ha
    refine ⟨r,hr,?_⟩
    intro b hb
    change R x b
    exact hTrans x a b ha (hLocal a a.2 b.2 (by simpa only [mem_ball,Subtype.dist_eq] using hb)))
  have hTc : IsOpen Tᶜ := Metric.isOpen_iff.2 (by
    intro a ha
    refine ⟨r,hr,?_⟩
    intro b hb hxb
    apply ha
    exact hTrans x b a hxb (hSymm a b (hLocal a a.2 b.2 (by simpa only [mem_ball,Subtype.dist_eq] using hb))))
  let _ : ConnectedSpace S := isConnected_iff_connectedSpace.1 hS
  have hxT : (⟨x,hx⟩ : S) ∈ T := by
    change Tendsto (fun n ↦ dist (f n x) (f n x)) atTop (𝓝 0)
    simpa only [dist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  have hUniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hTc,hTo⟩ ⟨⟨x,hx⟩,hxT⟩
  exact (show (⟨y,hy⟩ : S) ∈ T by rw [hUniv]; exact mem_univ _)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_neck_bypass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_neck_bypass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_dist_zero_of_small_within_derivative_on_boundary_corridor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_dist_zero_of_small_within_derivative_on_boundary_corridor
