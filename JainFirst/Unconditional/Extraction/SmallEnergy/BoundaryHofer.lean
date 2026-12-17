module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChart
public import TauCeti.Analysis.Hofer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Small energy, boundary: Hofer's lemma on relative balls of the half-plane

The image hypothesis of a chart estimate is removed as in McDuff–Salamon, *J-holomorphic curves*,
2nd ed., §4.2–4.3 (the chart-free form of Lemma 4.3.1): Hofer's lemma selects a point `x'` and a
scale on which `‖d(ι ∘ u)‖` is at most twice its value at `x'`, and on a relative ball of radius
`a ≤ η / (4 ‖d(ι ∘ u)(x')‖)` the image has diameter below `η`. On the closed half-plane `H` the
lemma is applied to the even reflection `ϕ(s, |t|)` of `ϕ` (`hofer_upperHalf`), and the
reduction from a chart estimate on such relative balls to the chart-free estimate is
`sq_mul_sq_le_of_hofer_upperHalf`.
-/

@[expose] public noncomputable section

open Filter Function Metric Real Set Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

/-- The reflection `(s, t) ↦ (s, |t|)` onto the closed upper half-plane. -/
def reflectHalf (y : ℝ × ℝ) : ℝ × ℝ := (y.1, |y.2|)

theorem continuous_reflectHalf : Continuous reflectHalf :=
  continuous_fst.prodMk continuous_snd.abs

theorem reflectHalf_mem (y : ℝ × ℝ) : reflectHalf y ∈ upperHalf :=
  mem_upperHalf.2 (abs_nonneg _)

theorem reflectHalf_of_mem {y : ℝ × ℝ} (hy : y ∈ upperHalf) : reflectHalf y = y := by
  simp [reflectHalf, abs_of_nonneg (mem_upperHalf.1 hy)]

theorem dist_reflectHalf_le {y z : ℝ × ℝ} (hz : z ∈ upperHalf) :
    dist (reflectHalf y) z ≤ dist y z := by
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max le_rfl ?_
  simp only [reflectHalf, Real.dist_eq]
  have hz2 : 0 ≤ z.2 := mem_upperHalf.1 hz
  calc abs (abs y.2 - z.2) = abs (abs y.2 - abs z.2) := by rw [abs_of_nonneg hz2]
    _ ≤ abs (y.2 - z.2) := abs_abs_sub_abs_le_abs_sub _ _

/-- **Hofer's lemma on the closed upper half-plane.** For `ϕ ≥ 0` continuous on the relative
closed ball of radius `3ε` about `z₀ ∈ H` there are `0 < ε' ≤ ε` and `x' ∈ H` within `2ε` of `z₀`
with `ε ϕ(z₀) ≤ ε' ϕ(x')` and `ϕ ≤ 2 ϕ(x')` on the relative closed ball of radius `ε'` about
`x'`. -/
theorem hofer_upperHalf {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ upperHalf) {ε : ℝ} (hε : 0 < ε)
    {ϕ : ℝ × ℝ → ℝ} (hϕ : ContinuousOn ϕ (closedBall z₀ (3 * ε) ∩ upperHalf))
    (hϕ₀ : ∀ y ∈ closedBall z₀ (3 * ε) ∩ upperHalf, 0 ≤ ϕ y) :
    ∃ ε' > 0, ∃ x' ∈ upperHalf, ε' ≤ ε ∧ dist x' z₀ ≤ 2 * ε ∧ ε * ϕ z₀ ≤ ε' * ϕ x' ∧
      ∀ y ∈ upperHalf, dist x' y ≤ ε' → ϕ y ≤ 2 * ϕ x' := by
  set ϕ' : ℝ × ℝ → ℝ := ϕ ∘ reflectHalf with hϕ'_def
  have hmaps : MapsTo reflectHalf (closedBall z₀ (3 * ε)) (closedBall z₀ (3 * ε) ∩ upperHalf) :=
    fun y hy ↦ ⟨mem_closedBall.2 ((dist_reflectHalf_le hz₀).trans (mem_closedBall.1 hy)),
      reflectHalf_mem y⟩
  have hc : ContinuousOn ϕ' (closedBall z₀ (3 * ε)) :=
    hϕ.comp continuous_reflectHalf.continuousOn hmaps
  obtain ⟨ε', hε', x, hε'ε, hxz, hϕx, hball⟩ := TauCeti.hofer_of_continuousOn_closedBall z₀ hε hc
    fun y hy ↦ hϕ₀ _ (hmaps hy)
  refine ⟨ε', hε', reflectHalf x, reflectHalf_mem x, hε'ε,
    (dist_reflectHalf_le hz₀).trans hxz, ?_, fun y hy hdy ↦ ?_⟩
  · simpa [hϕ'_def, reflectHalf_of_mem hz₀] using hϕx
  · have hy2 : 0 ≤ y.2 := mem_upperHalf.1 hy
    by_cases hx2 : 0 ≤ x.2
    · have hxr : reflectHalf x = x := reflectHalf_of_mem (mem_upperHalf.2 hx2)
      rw [hxr] at hdy
      have := hball y hdy
      simp only [hϕ'_def, Function.comp_apply, reflectHalf_of_mem hy, hxr] at this
      rw [hxr]
      exact this
    · replace hx2 := not_le.1 hx2
      set y' : ℝ × ℝ := (y.1, -y.2)
      have hy' : reflectHalf y' = y := by
        simp [reflectHalf, y', abs_of_nonneg hy2]
      have hd : dist x y' = dist (reflectHalf x) y := by
        rw [Prod.dist_eq, Prod.dist_eq]
        simp only [reflectHalf, y', Real.dist_eq, abs_of_neg hx2]
        congr 1
        rw [show x.2 - -y.2 = -(-x.2 - y.2) by ring, abs_neg]
      have := hball y' (hd ▸ hdy)
      simpa [hϕ'_def, hy'] using this


/-- **From local estimates on small relative balls to the chart-free estimate** (the Hofer
argument of McDuff–Salamon §4.3 on the half-plane). Let `f` be `C¹` on the relative square
`B_r(z₀) ∩ H`. Suppose that at every point `x'` of it and every scale `a ≤ r/4` such that the
relative ball `B_a(x') ∩ H` lies in `B_r(z₀)` and `f` moves it by less than `η`, one has
`a² ‖df(x')‖² ≤ K (r² + E)`. If `r² + E < η² / (16 (K + 1))` then
`r² ‖df(z₀)‖² ≤ 16 K (r² + E)`. Derivatives are taken within `H`. -/
theorem sq_mul_sq_le_of_hofer_upperHalf {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ × ℝ → Y} {z₀ : ℝ × ℝ} {r η K E : ℝ}
    (hz₀ : z₀ ∈ upperHalf) (hr : 0 < r) (hη : 0 < η) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hsmall : r ^ 2 + E < η ^ 2 / (16 * (K + 1)))
    (hf : ContDiffOn ℝ 1 f (ball z₀ r ∩ upperHalf))
    (hloc : ∀ x' ∈ ball z₀ r ∩ upperHalf, ∀ a > 0, a ≤ r / 4 →
      ball x' a ∩ upperHalf ⊆ ball z₀ r →
      (∀ y ∈ ball x' a ∩ upperHalf, dist (f y) (f x') < η) →
      a ^ 2 * ‖fderivWithin ℝ f upperHalf x'‖ ^ 2 ≤ K * (r ^ 2 + E)) :
    r ^ 2 * ‖fderivWithin ℝ f upperHalf z₀‖ ^ 2 ≤ 16 * K * (r ^ 2 + E) := by
  set S := ball z₀ r ∩ upperHalf with hS_def
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_ball_inter_upperHalf z₀ r
  have hfd : ∀ y ∈ S, fderivWithin ℝ f upperHalf y = fderivWithin ℝ f S y := fun y hy ↦ by
    rw [hS_def, inter_comm, fderivWithin_inter (isOpen_ball.mem_nhds hy.1)]
  set ϕ : ℝ × ℝ → ℝ := fun y ↦ ‖fderivWithin ℝ f upperHalf y‖ with hϕ_def
  have hϕc : ContinuousOn ϕ S :=
    ((hf.continuousOn_fderivWithin hSu le_rfl).norm).congr fun y hy ↦ by
      simp only [hϕ_def, hfd y hy]
  set ε := r / 4 with hε_def
  have hε : 0 < ε := by positivity
  have h3 : closedBall z₀ (3 * ε) ∩ upperHalf ⊆ S :=
    fun y hy ↦ ⟨closedBall_subset_ball (by linarith) hy.1, hy.2⟩
  obtain ⟨ε', hε', x', hx'H, hε'ε, hx'z, hϕx, hmax⟩ :=
    hofer_upperHalf hz₀ hε (hϕc.mono h3) fun y _ ↦ norm_nonneg _
  have hx'S : x' ∈ S := ⟨mem_ball.2 (by linarith), hx'H⟩
  have hϕ0 : 0 ≤ ϕ z₀ := norm_nonneg _
  change r ^ 2 * ϕ z₀ ^ 2 ≤ 16 * K * (r ^ 2 + E)
  rcases (norm_nonneg (fderivWithin ℝ f upperHalf x')).eq_or_lt with h0 | hpos
  · have hz : ϕ z₀ = 0 := by
      have : ε * ϕ z₀ ≤ 0 := by
        have h1 : ε' * ϕ x' = 0 := by simp [hϕ_def, ← h0]
        linarith
      nlinarith
    rw [hz]
    have : 0 ≤ 16 * K * (r ^ 2 + E) := by positivity
    simpa using this
  set Mx := ϕ x' with hMx
  set a := min ε' (η / (4 * Mx)) with ha_def
  have ha : 0 < a := lt_min hε' (by positivity)
  have haε' : a ≤ ε' := min_le_left _ _
  have haη : a * (4 * Mx) ≤ η := by
    have := min_le_right ε' (η / (4 * Mx))
    rwa [← ha_def, le_div_iff₀ (by positivity)] at this
  have hsub : ball x' a ∩ upperHalf ⊆ ball z₀ r := fun y hy ↦ by
    have hy1 := mem_ball.1 hy.1
    rw [mem_ball]
    have := dist_triangle y x' z₀
    linarith
  -- The image of the relative ball of radius `a` stays within `η`.
  have hconv : Convex ℝ (ball x' a ∩ upperHalf) :=
    (convex_ball x' a).inter (convex_halfSpace_ge (f := fun z : ℝ × ℝ ↦ z.2)
      (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have hsubS : ball x' a ∩ upperHalf ⊆ S := fun y hy ↦ ⟨hsub hy, hy.2⟩
  have hdiff : DifferentiableOn ℝ f (ball x' a ∩ upperHalf) :=
    (hf.differentiableOn one_ne_zero).mono hsubS
  have hbound : ∀ y ∈ ball x' a ∩ upperHalf,
      ‖fderivWithin ℝ f (ball x' a ∩ upperHalf) y‖ ≤ 2 * Mx := by
    intro y hy
    rw [inter_comm, fderivWithin_inter (isOpen_ball.mem_nhds hy.1)]
    exact hmax y hy.2 (by rw [dist_comm]; exact (mem_ball.1 hy.1).le.trans haε')
  have himage : ∀ y ∈ ball x' a ∩ upperHalf, dist (f y) (f x') < η := by
    intro y hy
    have hx'in : x' ∈ ball x' a ∩ upperHalf := ⟨mem_ball_self ha, hx'H⟩
    have h := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound hx'in hy
    rw [dist_eq_norm]
    have hy' : ‖y - x'‖ < a := by rw [← dist_eq_norm]; exact hy.1
    calc ‖f y - f x'‖ ≤ 2 * Mx * ‖y - x'‖ := h
      _ ≤ 2 * Mx * a := by gcongr
      _ < η := by nlinarith
  have key := hloc x' hx'S a ha (haε'.trans (hε'ε.trans le_rfl)) hsub himage
  have hM0 : Mx ≠ 0 := hpos.ne'
  by_cases hcase : ε' ≤ η / (4 * Mx)
  · have haeq : a = ε' := min_eq_left hcase
    have h1 : ε * ϕ z₀ ≤ a * Mx := by rw [haeq]; exact hϕx
    have h2 : (ε * ϕ z₀) ^ 2 ≤ (a * Mx) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hr4 : r = 4 * ε := by rw [hε_def]; ring
    calc r ^ 2 * ϕ z₀ ^ 2 = 16 * (ε * ϕ z₀) ^ 2 := by rw [hr4]; ring
      _ ≤ 16 * (a * Mx) ^ 2 := by gcongr
      _ = 16 * (a ^ 2 * Mx ^ 2) := by ring
      _ ≤ 16 * (K * (r ^ 2 + E)) := by gcongr
      _ = 16 * K * (r ^ 2 + E) := by ring
  · exfalso
    have haeq : a = η / (4 * Mx) := min_eq_right (le_of_not_ge hcase)
    have haM : a * Mx = η / 4 := by rw [haeq, ← div_div, div_mul_cancel₀ _ hM0]
    have h1 : η ^ 2 / 16 ≤ K * (r ^ 2 + E) := by
      have h' : (a * Mx) ^ 2 = η ^ 2 / 16 := by rw [haM]; ring
      calc η ^ 2 / 16 = a ^ 2 * Mx ^ 2 := by rw [← h']; ring
        _ ≤ K * (r ^ 2 + E) := key
    have h3 : K * (r ^ 2 + E) ≤ K * (η ^ 2 / (16 * (K + 1))) :=
      mul_le_mul_of_nonneg_left hsmall.le hK
    have h4 : K * (η ^ 2 / (16 * (K + 1))) = η ^ 2 / 16 - η ^ 2 / (16 * (K + 1)) := by
      field_simp
      ring
    have h5 : 0 < η ^ 2 / (16 * (K + 1)) := by positivity
    linarith

end JainFirst.Unconditional.Extraction.SmallEnergy
