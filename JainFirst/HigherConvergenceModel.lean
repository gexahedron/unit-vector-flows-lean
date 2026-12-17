module

public import JainFirst.HigherConvergenceBoundary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Derivative equicontinuity through moving adapted coordinates

The first-derivative bound may be measured in a fixed embedding. Convergence of the chart
differentials transfers that bound into adapted coordinates. The boundary equation gives
equicontinuity there, and convergence of the inverse-chart differentials transfers it back.
All coordinate identities and convergence assumptions are explicit.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

/-- Moving adapted coordinates preserve the boundary derivative estimate. Only first
derivatives of the embedded maps need to be bounded; both coordinate differentials must
converge jointly along the maps. The Cauchy–Riemann field converges spatially in C¹. -/
theorem equicontinuousWithinAt_embedded_derivatives_of_moving_adapted_coordinates
    {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) (hx₀ : x.im = 0)
    {f : ℕ → ℂ → W} {g : ℕ → ℂ → F × F}
    {q : ℕ → W → F × F} {b : ℕ → F × F → W}
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hq : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U, ContDiffAt ℝ 2 (q n) (f n z))
    (hb : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U, ContDiffAt ℝ 2 (b n) (g n z))
    (hgq : ∀ n, EqOn (g n) (q n ∘ f n) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hfb : ∀ n, EqOn (b n ∘ g n) (f n) ({z : ℂ | 0 ≤ z.im} ∩ U))
    {Q : W →L[ℝ] F × F} {B₀ : (F × F) →L[ℝ] W}
    (hDq : Tendsto (fun a : ℕ × ℂ ↦ fderiv ℝ (q a.1) (f a.1 a.2))
      (atTop ×ˢ 𝓝[{z : ℂ | 0 ≤ z.im} ∩ U] x) (𝓝 Q))
    (hDb : Tendsto (fun a : ℕ × ℂ ↦ fderiv ℝ (b a.1) (g a.1 a.2))
      (atTop ×ˢ 𝓝[{z : ℂ | 0 ≤ z.im} ∩ U] x) (𝓝 B₀))
    {A : ℕ → (F × F) → (F × F) →L[ℝ] (F × F)}
    {A₀ : (F × F) → (F × F) →L[ℝ] (F × F)} {p : F × F}
    (hA : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U, ContDiffAt ℝ 1 (A n) (g n z))
    (hconv : TendstoContDiffAt ℝ 1 A A₀ atTop p)
    (hCR : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      fderivWithin ℝ (g n) ({z : ℂ | 0 ≤ z.im} ∩ U) z I =
        A n (g n z) (fderivWithin ℝ (g n) ({z : ℂ | 0 ≤ z.im} ∩ U) z 1))
    (hsq : ∀ n, ∀ z ∈ {z : ℂ | 0 < z.im} ∩ U, ∀ v,
      A n (g n z) (A n (g n z) v) = -v)
    (hL : ∀ n, ∀ z ∈ U, z.im = 0 → (g n z).2 = 0)
    (hstd : ∀ n, ∀ z ∈ U, z.im = 0 → ∀ v, A n (g n z) v = (-v.2, v.1))
    {C : ℝ} (hbd : ∀ n, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      ‖fderivWithin ℝ (f n) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ C)
    (hlim : Tendsto (fun a : ℕ × ℂ ↦ g a.1 a.2)
      (atTop ×ˢ 𝓝[{z : ℂ | 0 ≤ z.im} ∩ U] x) (𝓝 p)) :
    EquicontinuousWithinAt
      (fun n ↦ fderivWithin ℝ (f n) ({z : ℂ | 0 ≤ z.im} ∩ U))
      ({z : ℂ | 0 ≤ z.im} ∩ U) x := by
  let H := {z : ℂ | 0 ≤ z.im}
  let S := H ∩ U
  have hxS : x ∈ S := ⟨hx₀.ge, hx⟩
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hU
  have hg (n : ℕ) : ContDiffOn ℝ 2 (g n) S := by
    have hcomp : ContDiffOn ℝ 2 (q n ∘ f n) S :=
      fun z hz ↦ (hq n z hz).comp_contDiffWithinAt z (hf n z hz)
    exact ContDiffOn.congr hcomp (hgq n)
  have hqe : EquicontinuousWithinAt (fun n z ↦ fderiv ℝ (q n) (f n z)) S x :=
    equicontinuousWithinAt_of_joint_tendsto hxS hDq fun n ↦
      ((hq n x hxS).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt
        (hf n x hxS).continuousWithinAt
  obtain ⟨D, hD⟩ := (isBounded_range_of_tendsto _
    (hDq.comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hxS)))).exists_norm_le
  have hnear : ∀ᶠ z in 𝓝[S] x, ∀ n, ‖fderiv ℝ (q n) (f n z)‖ ≤ |D| + 1 := by
    filter_upwards [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1
      hqe 1 one_pos] with z hz n
    have hd := hD _ (mem_range_self n)
    change ‖fderiv ℝ (q n) (f n x)‖ ≤ D at hd
    have ht := norm_le_norm_add_norm_sub (fderiv ℝ (q n) (f n x))
      (fderiv ℝ (q n) (f n z))
    rw [← dist_eq_norm] at ht
    linarith [hz n, le_abs_self D]
  obtain ⟨r, hr, hrnear⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU x hx
  let ρ := min r s / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hs)
  let T := H ∩ ball x ρ
  have hTS : T ⊆ S := fun z hz ↦ ⟨hz.1, hsU (ball_subset_ball
    ((half_le_self (lt_min hr hs).le).trans (min_le_right _ _)) hz.2)⟩
  have hT : UniqueDiffOn ℝ T := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hn : 𝓝[T] x = 𝓝[S] x := by
    rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds x hρ)),
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hx))]
  have hderiv (a : ℂ → W) (z : ℂ) (hz : z ∈ T) :
      fderivWithin ℝ a T z = fderivWithin ℝ a S z := by
    rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2),
      fderivWithin_inter (hU.mem_nhds (hTS hz).2)]
  have hderivg (a : ℂ → F × F) (z : ℂ) (hz : z ∈ T) :
      fderivWithin ℝ a T z = fderivWithin ℝ a S z := by
    rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2),
      fderivWithin_inter (hU.mem_nhds (hTS hz).2)]
  have hgBound (n : ℕ) (z : ℂ) (hz : z ∈ T) :
      ‖fderivWithin ℝ (g n) T z‖ ≤ (|D| + 1) * |C| := by
    rw [fderivWithin_congr' ((hgq n).mono hTS) hz,
      fderivWithin_comp z ((hq n z (hTS hz)).differentiableAt
        (by norm_num)).differentiableWithinAt
        (((hf n).mono hTS).differentiableOn (by norm_num) z hz)
        (mapsTo_univ _ _) (hT z hz), fderivWithin_univ]
    apply (opNorm_comp_le _ _).trans
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · exact hrnear ⟨ball_subset_ball
        ((half_le_self (lt_min hr hs).le).trans (min_le_left _ _)) hz.2, hTS hz⟩ n
    · rw [hderiv _ z hz]
      exact (hbd n z (hTS hz)).trans (le_abs_self _)
  have heq : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (g n) T) T x :=
    equicontinuousWithinAt_fderivWithin_of_converging_adapted_equation isOpen_ball
      (fun n ↦ (hg n).mono hTS) (fun n z hz ↦ hA n z (hTS hz)) hconv
      (fun n z hz ↦ by
        change (fderivWithin ℝ (g n) T z) I = _
        rw [hderivg _ z hz]
        exact hCR n z (hTS hz))
      (fun n z hz ↦ by
        have hi : 0 < z.im := hz.1
        exact hsq n z ⟨hi, (hTS ⟨hi.le, hz.2⟩).2⟩)
      (fun n z hz hz₀ ↦ hL n z (hTS ⟨hz₀.ge, hz⟩).2 hz₀)
      (fun n z hz hz₀ ↦ hstd n z (hTS ⟨hz₀.ge, hz⟩).2 hz₀)
      hgBound (mem_ball_self hρ) hx₀ (by rwa [hn])
  have hbe : EquicontinuousWithinAt (fun n z ↦ fderiv ℝ (b n) (g n z)) T x :=
    equicontinuousWithinAt_of_joint_tendsto ⟨hx₀.ge, mem_ball_self hρ⟩ (by rwa [hn]) fun n ↦
      ((hb n x hxS).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt
        (((hg n).mono hTS) x ⟨hx₀.ge, mem_ball_self hρ⟩).continuousWithinAt
  obtain ⟨Db, hDb'⟩ := (isBounded_range_of_tendsto _
    (hDb.comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hxS)))).exists_norm_le
  have hcomp := equicontinuousWithinAt_fderivWithin_comp_of_equicontinuousWithinAt hT
    ⟨hx₀.ge, mem_ball_self hρ⟩ (fun n ↦ ((hg n).mono hTS).differentiableOn (by norm_num))
    (fun n z hz ↦ (hb n z (hTS hz)).differentiableAt (by norm_num)) heq hbe
    (B := max ((|D| + 1) * |C|) Db) (fun n ↦
      ⟨(hgBound n x ⟨hx₀.ge, mem_ball_self hρ⟩).trans (le_max_left _ _),
        (hDb' _ (mem_range_self n)).trans (le_max_right _ _)⟩)
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hcomp ⊢
  intro ε hε
  filter_upwards [hn ▸ hcomp ε hε, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds x hρ)] with z hz hzS hzball n
  have hxT : x ∈ T := ⟨hx₀.ge, mem_ball_self hρ⟩
  have hzT : z ∈ T := ⟨hzS.1, hzball⟩
  have hh := hz n
  rw [fderivWithin_congr' ((hfb n).mono hTS) hxT,
    fderivWithin_congr' ((hfb n).mono hTS) hzT,
    hderiv _ x hxT, hderiv _ z hzT] at hh
  exact hh

end JainFirst.HigherConvergence
