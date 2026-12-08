module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableAscoli
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit
public import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Locally bounded gradients yield one common subsequence on a comparable
closed half-plane minus any closed collection of removed points.
Equicontinuity is local on convex half-balls, not assumed on a punctured
annulus or inferred from a fictitious global convexity. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7300000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_comparable_value_limit_of_local_gradient_bounds
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) {u : ℕ → ℂ → M} {U : Set ℂ} (hU : IsOpen U)
    {O : ℕ → Set ℂ} (hOpen : ∀ n, IsOpen (O n))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ HP ∩ U → ∀ᶠ n in atTop, T ⊆ O n)
    (hSmooth : ∀ n, ContMDiffOn IC I 3 (u n) (HP ∩ O n))
    (hConf : ∀ n, MapsTo (u n) (HP ∩ O n) K)
    (hBound : ∀ T : Set ℂ, IsCompact T → T ⊆ HP ∩ U → ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ T, ‖fderivWithin ℝ (e ∘ u n) HP z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContinuousOn v (HP ∩ U) ∧
      MapsTo v (HP ∩ U) K ∧ TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop (HP ∩ U) := by
  classical
  let S := HP ∩ U
  have hHP : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  let _ : LocallyCompactSpace S := (hHP.isLocallyClosed.inter hU.isLocallyClosed).locallyCompactSpace
  let E := CompactExhaustion.choice S
  let P (m : ℕ) := (Subtype.val : S → ℂ) '' E m
  have hPs (m : ℕ) : P m ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.2
  have hPk (m : ℕ) : IsCompact (P m) := (E.isCompact m).image continuous_subtype_val
  have hNear (m : ℕ) (x : ℂ) (hx : x ∈ P m) : P (m+1) ∈ 𝓝[S] x := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [nhdsWithin_eq_map_subtype_coe y.2]
    exact mem_map.2 (mem_of_superset (mem_interior_iff_mem_nhds.1 (E.subset_interior_succ m hy))
      (fun q hq ↦ mem_image_of_mem Subtype.val hq))
  have hNhd (x : ℂ) (hx : x ∈ S) : ∃ m, x ∈ P m ∧ P m ∈ 𝓝[S] x := by
    obtain ⟨m,hm⟩ := E.exists_mem ⟨x,hx⟩
    exact ⟨m+1,mem_image_of_mem Subtype.val (E.subset_succ m hm),hNear m x ⟨⟨x,hx⟩,hm,rfl⟩⟩
  have hPnext (m : ℕ) : P m ⊆ P (m+1) := image_mono (E.subset_succ m)
  have hCompact (m : ℕ) : ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ e ∘ u (n+N)) (P m) ∧
      ∀ x ∈ P m, ∃ Q, IsCompact Q ∧ ∀ n, (e ∘ u (n+N)) x ∈ Q := by
    obtain ⟨C,hC⟩ := hBound (P (m+1)) (hPk _) (hPs _)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hC.and (hExhaust (P (m+1)) (hPk _) (hPs _)))
    have hData (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
    refine ⟨N,?_,fun x hx ↦ ⟨e '' K,hK.image he.continuous,fun n ↦ mem_image_of_mem e
      (hConf _ ⟨(hPs _ hx).1,(hData n).2 (hPnext m hx)⟩)⟩⟩
    intro x hx
    have hxS := hPs _ hx
    obtain ⟨rP,hrP,hP⟩ := Metric.mem_nhdsWithin_iff.1 (hNear m x hx)
    obtain ⟨rU,hrU,hUU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxS.2)
    let r := min rP rU
    have hr : 0 < r := lt_min hrP hrU
    let D := HP ∩ closedBall x (r/2)
    have hD (z : ℂ) (hz : z ∈ D) : z ∈ P (m+1) := by
      have hZ := closedBall_subset_ball (by linarith : r/2 < r) hz.2
      have hzU : z ∈ U := hUU (ball_subset_ball (min_le_right _ _) hZ)
      exact hP ⟨ball_subset_ball (min_le_left _ _) hZ,⟨hz.1,hzU⟩⟩
    have hDC : Convex ℝ D := (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)
    have hDcl : IsClosed D := hHP.inter isClosed_closedBall
    have hDthick : (interior D).Nonempty := by
      let y := x + ((r/4 : ℝ) : ℂ)*Complex.I
      have hy : y.im > 0 := by
        have hh : 0 ≤ x.im := hxS.1
        simp [y,Complex.mul_im]
        linarith
      have hy' : y ∈ ball x (r/2) := by
        rw [mem_ball,dist_eq_norm]
        simp only [y,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
        rw [abs_of_pos (show 0 < r/4 by positivity)]
        linarith
      refine ⟨y,?_⟩
      rw [interior_inter,interior_closedBall _ (by positivity : r/2 ≠ 0)]
      refine ⟨?_,hy'⟩
      rw [mem_interior_iff_mem_nhds]
      exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hy)
        (fun z hh ↦ (show 0 < z.im from hh).le)
    have hUn := uniqueDiffOn_convex hDC hDthick
    have hF (n : ℕ) : ContDiffOn ℝ 3 (e ∘ u (n+N)) (HP ∩ O (n+N)) :=
      contMDiffOn_iff_contDiffOn.1 ((heS.of_le (by simp)).comp_contMDiffOn (hSmooth _))
    have hDI (n : ℕ) : D ⊆ HP ∩ O (n+N) := fun z hz ↦ ⟨hz.1,(hData n).2 (hD z hz)⟩
    have hFD (n : ℕ) (z : ℂ) (hz : z ∈ D) :
        ‖fderivWithin ℝ (e ∘ u (n+N)) D z‖ ≤ C := by
      rw [fderivWithin_subset (hDI n) (hUn z hz)
        ((hF n).differentiableOn (by norm_num) z (hDI n hz)),
        fderivWithin_inter ((hOpen _).mem_nhds (hDI n hz).2)]
      exact (hData n).1 z (hD z hz)
    have hE := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
      hDcl hDC (fun n ↦ ((hF n).mono (hDI n)).differentiableOn (by norm_num))
      (fun _ _ hKD ↦ ⟨C,fun n z hz ↦ hFD n z (hKD hz)⟩)
    have hxD : x ∈ D := ⟨hxS.1,mem_closedBall_self (by positivity)⟩
    have hDN : D ∈ 𝓝[P m] x := Metric.mem_nhdsWithin_iff.2 ⟨r/2,by positivity,
      fun z hz ↦ ⟨(hPs _ hz.2).1,ball_subset_closedBall hz.1⟩⟩
    intro V hV
    exact ((hE x hxD) V hV).filter_mono
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hDN))
  obtain ⟨σ,w,hσ,hw,hlim⟩ :=
    exists_locallyUniformlyOn_subseq_of_compact_neck_exhaustion (f := fun n ↦ e ∘ u n) hPk hPs hNhd hCompact
  have hwK : MapsTo w S (e '' K) := by
    intro z hz
    obtain ⟨m,hm,_⟩ := hNhd z hz
    apply (hK.image he.continuous).isClosed.mem_of_tendsto (hlim.tendsto_at hz)
    exact (hσ.tendsto_atTop.eventually (hExhaust (P m) (hPk _) (hPs _))).mono
      (fun n hn ↦ mem_image_of_mem e (hConf _ ⟨hz.1,hn hm⟩))
  let _ : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hRead : EqOn (e ∘ v) w S := fun z hz ↦
    invFun_eq (by obtain ⟨x,_,hx⟩ := hwK hz; exact ⟨x,hx⟩)
  have hvK : MapsTo v S K := by
    intro z hz
    obtain ⟨x,hx,hx'⟩ := hwK hz
    have h := he.injective ((hRead hz).trans hx'.symm)
    rwa [h]
  have hv : ContinuousOn v S := he.isInducing.continuousOn_iff.2 (hw.congr hRead)
  exact ⟨σ,v,hσ,hv,hvK,hlim.congr_right hRead.symm⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_comparable_value_limit_of_local_gradient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_comparable_value_limit_of_local_gradient_bounds
