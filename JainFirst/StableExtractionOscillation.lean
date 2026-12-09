module

public import JainFirst.StableExtractionArea
public import JainFirst.CompactnessG3dSubsequence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Topology.Sequences
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# No derivative blow-up on a full-area component

The existing relative-ball mean-value inequality makes every derivative blow-up point
carry a positive area cost. Compact-subset area convergence to a full-area density rules
out that cost. Compactness of the closed source then bounds the derivatives everywhere,
including at the boundary and at the excluded nodes.

Consequently, local convergence off finitely many nodes upgrades to uniform convergence
on the closed disc. This proves a full-area no-neck statement without assuming vanishing
node oscillation. It does not construct the full-area component.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StableExtraction

local notation "𝔻" => closedBall (0 : ℂ) 1

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A relative-ball mean-value estimate and convergence to a full-area density bound the
derivatives on the entire closed disc. No boundary derivative equicontinuity is assumed. -/
theorem exists_bound_fderivWithin_of_full_area {u : ℕ → ℂ → W}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) 𝔻)
    {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (Z : Finset ℂ) {A : ℝ}
    (he : ∀ n, IntegrableOn (e n) 𝔻)
    (hg : IntegrableOn g 𝔻)
    (hnonneg : ∀ n z, z ∈ 𝔻 → 0 ≤ e n z)
    (hA : Tendsto (fun n ↦ ∫ z in 𝔻, e n z) atTop (𝓝 A))
    (hmin : A ≤ ∫ z in 𝔻, g z)
    (hlim : ∀ K, IsCompact K → K ⊆ 𝔻 \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)))
    {η δ B R : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hB : 0 < B) (hR : 0 < R)
    (hmv : ∀ n, ∀ x ∈ 𝔻, ∀ r ∈ Ioo 0 R,
      MapsTo (u n) (ball x r ∩ 𝔻) (ball (u n x) η) →
      (∫ z in ball x r ∩ 𝔻, e n z) < δ →
      r ^ 2 * ‖fderivWithin ℝ (u n) 𝔻 x‖ ^ 2 ≤
        B * ∫ z in ball x r ∩ 𝔻, e n z) :
    ∃ C : ℝ, ∀ n, ∀ z ∈ 𝔻,
      ‖fderivWithin ℝ (u n) 𝔻 z‖ ≤ C := by
  have huniq : UniqueDiffOn ℝ 𝔻 := by
    exact uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.mpr one_pos)
  have hc (n : ℕ) : ContinuousOn
      (fun z ↦ ‖fderivWithin ℝ (u n) 𝔻 z‖) 𝔻 :=
    ((hu n).continuousOn_fderivWithin huniq le_rfl).norm
  by_contra! hbound
  obtain ⟨σ, hσ, z, hz, x, hx, hzx, hblow⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_strictMono_tendsto_atTop
      (fun n ↦ (isCompact_closedBall (0 : ℂ) 1).bddAbove_image (hc n)) hbound
  have hcost := eventually_area_ge_of_fderivWithin_tendsto_atTop isClosed_closedBall
    (convex_closedBall (0 : ℂ) 1) huniq (fun n ↦ hu (σ n)) (fun n ↦ hnonneg (σ n))
    (fun n ↦ he (σ n)) hη hB hR (fun n ↦ hmv (σ n)) hz hzx hblow
  exact not_concentration_of_full_area Z (fun n ↦ he (σ n)) hg (fun n ↦ hnonneg (σ n))
    (hA.comp hσ.tendsto_atTop) hmin
    (fun K hK hKZ ↦ (hlim K hK hKZ).comp hσ.tendsto_atTop) x
    (lt_min hδ (div_pos (pow_pos (div_pos hη (by norm_num)) 2) hB)) hcost

private theorem closedDisc_subset_closure_sdiff_finset (Z : Finset ℂ) :
    𝔻 ⊆ closure (𝔻 \ (↑Z : Set ℂ)) := by
  have hd : Dense (↑Z : Set ℂ)ᶜ := Z.finite_toSet.countable.dense_compl ℝ
  have hb : ball (0 : ℂ) 1 ⊆ closure (𝔻 \ (↑Z : Set ℂ)) := by
    intro x hx
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨w, hw, hwZ⟩ :=
      hd.inter_open_nonempty (ball x ε ∩ ball 0 1) (isOpen_ball.inter isOpen_ball)
        ⟨x, mem_ball_self hε, hx⟩
    exact ⟨w, ⟨ball_subset_closedBall hw.2, hwZ⟩, by simpa [dist_comm] using hw.1⟩
  calc
    𝔻 = closure (ball (0 : ℂ) 1) := (closure_ball _ one_ne_zero).symm
    _ ⊆ _ := isClosed_closure.closure_subset_iff.2 hb

/-- A uniformly bounded within derivative controls image oscillation on every relative
ball, with one radius valid for every member of the sequence. -/
theorem small_image_oscillation_of_bound_fderivWithin {u : ℕ → ℂ → W}
    (hu : ∀ n, DifferentiableOn ℝ (u n) 𝔻) {C : ℝ}
    (hC : ∀ n, ∀ z ∈ 𝔻,
      ‖fderivWithin ℝ (u n) 𝔻 z‖ ≤ C)
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ n, ∀ x ∈ 𝔻 ∩ ball z r,
      ∀ y ∈ 𝔻 ∩ ball z r, dist (u n x) (u n y) < ε := by
  let C' := max C 0 + 1
  have hC' : 0 < C' := by dsimp [C']; positivity
  let r := ε / (4 * C')
  have hr : 0 < r := div_pos hε (by positivity)
  refine ⟨r, hr, fun n x hx y hy ↦ ?_⟩
  have hbound : dist (u n x) (u n y) ≤ C' * dist x y := by
    simpa only [dist_eq_norm] using
      (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderivWithin_le (hu n)
        (fun w hw ↦ (hC n w hw).trans (by dsimp [C']; linarith [le_max_left C 0])) hy.1 hx.1
  have hxy : dist x y < 2 * r := by
    have h₁ := mem_ball.1 hx.2
    have h₂ := mem_ball.1 hy.2
    rw [dist_comm y z] at h₂
    linarith [dist_triangle x z y]
  have hr' : C' * (2 * r) = ε / 2 := by dsimp [r]; field_simp; ring
  exact hbound.trans_lt ((mul_lt_mul_of_pos_left hxy hC').trans_le
    (by rw [hr']; linarith))

/-- Bounded derivatives and local uniform convergence off a finite node set imply uniform
convergence on the full closed disc, provided the proposed limit is continuous there. -/
theorem tendstoUniformlyOn_of_bound_fderivWithin {u : ℕ → ℂ → W} {v : ℂ → W}
    (hu : ∀ n, DifferentiableOn ℝ (u n) 𝔻)
    (hv : ContinuousOn v 𝔻) (Z : Finset ℂ)
    (hconv : TendstoLocallyUniformlyOn u v atTop (𝔻 \ (↑Z : Set ℂ)))
    {C : ℝ} (hC : ∀ n, ∀ z ∈ 𝔻,
      ‖fderivWithin ℝ (u n) 𝔻 z‖ ≤ C) :
    TendstoUniformlyOn u v atTop 𝔻 := by
  let C' := max C 0 + 1
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hLip (n : ℕ) (x : ℂ) (hx : x ∈ 𝔻) (y : ℂ)
      (hy : y ∈ 𝔻) : dist (u n x) (u n y) ≤ C' * dist x y := by
    simpa only [dist_eq_norm] using
      (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderivWithin_le (hu n)
        (fun w hw ↦ (hC n w hw).trans (by dsimp [C']; linarith [le_max_left C 0])) hy hx
  have hequi : EquicontinuousOn u 𝔻 := by
    intro x hx
    refine Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.2 fun ε hε ↦ ?_
    have hc : Continuous (fun y : ℂ ↦ C' * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    have ht : Tendsto (fun y : ℂ ↦ C' * dist y x) (𝓝[𝔻] x) (𝓝 0) := by
      simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hε)] with y hy hyε n
    rw [dist_comm (u n x) (u n y)]
    exact (hLip n y hy x hx).trans_lt hyε
  apply hequi.tendstoUniformlyOn_of_tendsto (isCompact_closedBall _ _)
  intro x hx
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨t, ht, ht'⟩ := Metric.mem_nhdsWithin_iff.1 ((hv x hx).preimage_mem_nhdsWithin
    (ball_mem_nhds (v x) (by positivity : 0 < ε / 3)))
  let r := min t (ε / (3 * C'))
  have hr : 0 < r := lt_min ht (div_pos hε (by positivity))
  obtain ⟨w, hw, hwx⟩ := Metric.mem_closure_iff.1
    (closedDisc_subset_closure_sdiff_finset Z hx) r hr
  have hwt : w ∈ ball x t := mem_ball.2
    ((by simpa only [dist_comm] using hwx : dist w x < r).trans_le (min_le_left _ _))
  have hvw : dist (v w) (v x) < ε / 3 := ht' ⟨hwt, hw.1⟩
  have hxy : C' * dist x w < ε / 3 := by
    have hd : dist x w < ε / (3 * C') := hwx.trans_le (min_le_right _ _)
    have hh := (mul_lt_mul_of_pos_left hd hC')
    have heq : C' * (ε / (3 * C')) = ε / 3 := by field_simp
    rwa [heq] at hh
  filter_upwards [(hconv.tendsto_at hw).eventually
    (ball_mem_nhds (v w) (by positivity : 0 < ε / 3))] with n hn
  have hn' : dist (u n w) (v w) < ε / 3 := mem_ball.1 hn
  have h₁ := dist_triangle (u n x) (u n w) (v x)
  have h₂ := dist_triangle (u n w) (v w) (v x)
  linarith [hLip n x hx w hw.1]

end JainFirst.StableExtraction
