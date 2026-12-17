module

public import JainFirst.Unconditional.Gluing.ParametricNewton

/-!
# Newton zeros in a moving slice: a-posteriori estimate and parameter continuity

Abstract Banach-space statements used by `strip-gluing--trine-coherent-corrections`.

* `norm_sub_le_of_sliceZero`: the Newton–Picard zero in the ball and in the slice `range Q` is within
  `2B‖f z‖` of every point `z` of the ball and the slice.
* `continuousAt_symm_sliceZero`: the zeros of a family of equations on moving spaces `E p`, carried to
  one fixed space `X` by isomorphisms `g p`, depend continuously on the parameter at `p₀`. Only the
  slice functionals pulled back to `X` need continuity (in operator norm at `p₀`); no continuity of the
  derivatives `D p`, of the right inverses `Q p` or of the slices themselves is assumed. The equation
  pulled back to `X` must be jointly continuous at the single point `(p₀, zero at p₀)`.

The existence and uniqueness of the zero is `JainFirst.StripGluing.exists_unique_zero_in_slice`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.StripGluing JainFirst.Unconditional.Gluing

set_option autoImplicit false

/-- (ii-a) A-posteriori estimate for the slice zero. -/
theorem norm_sub_le_of_sliceZero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F)
    (hQ : ‖Q‖ ≤ B)
    (hquadratic : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder f D x - remainder f D y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * B * C * r ≤ 1) {x z : E} (hx : x ∈ closedBall (0 : E) r) (hxQ : x ∈ Q.range)
    (hfx : f x = 0) (hz : z ∈ closedBall (0 : E) r) (hzQ : z ∈ Q.range) :
    ‖x - z‖ ≤ 2 * B * ‖f z‖ := by
  have hfix : picardMap f D Q x = x := picardMap_eq_self_of_zero hDQ hxQ hfx
  have hLip := norm_picardMap_sub_le hB hC hQ hsmall hquadratic hx hz
  have hTz : picardMap f D Q z - z = -Q (f z) := by
    obtain ⟨η, hη⟩ := hzQ
    have hzη : z = Q η := hη.symm
    have hDz : D z = η := by rw [hzη]; exact DFunLike.congr_fun hDQ η
    have hQDz : Q (D z) = z := by rw [hDz, hzη]
    rw [picardMap_eq, map_sub, hQDz]
    abel
  have hQz : ‖Q (f z)‖ ≤ B * ‖f z‖ := Q.le_of_opNorm_le hQ _
  have hsplit : x - z = (picardMap f D Q x - picardMap f D Q z) + (picardMap f D Q z - z) := by
    rw [hfix]
    abel
  have h1 : ‖x - z‖ ≤ (1 / 2) * ‖x - z‖ + B * ‖f z‖ := by
    calc ‖x - z‖ = ‖(picardMap f D Q x - picardMap f D Q z) + (picardMap f D Q z - z)‖ := by
          rw [← hsplit]
      _ ≤ ‖picardMap f D Q x - picardMap f D Q z‖ + ‖picardMap f D Q z - z‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖x - z‖ + B * ‖f z‖ := by
          rw [hTz, norm_neg]
          exact add_le_add hLip hQz
  linarith

/-- (ii-b) Continuity in the parameter of slice zeros on moving spaces identified with one fixed
space `X`. The slice functionals take values in any finite-dimensional space `V` (two phases: `ℝ × ℝ`). -/
theorem continuousAt_symm_sliceZero {P : Type*} [TopologicalSpace P] {p₀ : P}
    {X Y Z V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E : P → Type*} [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
    (g : ∀ p, X ≃L[ℝ] E p) (reader : P → X →L[ℝ] Z)
    (hreader : ∀ p w, ‖g p w‖ = ‖reader p w‖) (hreaderc : ContinuousAt reader p₀)
    {K : ℝ} (hinv : ∀ᶠ p in 𝓝 p₀, ‖((g p).symm : E p →L[ℝ] X)‖ ≤ K)
    (f : ∀ p, E p → Y) (D : ∀ p, E p →L[ℝ] Y) (Q : ∀ p, Y →L[ℝ] E p)
    (Λ : P → X →L[ℝ] V) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ Y) (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ u ∈ closedBall (0 : E p) r, ∀ v ∈ closedBall (0 : E p) r,
      ‖remainder (f p) (D p) u - remainder (f p) (D p) v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hsmall : 4 * B * C * r ≤ 1)
    (hrange : ∀ p y, Λ p ((g p).symm (Q p y)) = 0)
    (hslice : ∀ p w, Λ p w = 0 → g p w ∈ (Q p).range)
    (hΛ : ContinuousAt Λ p₀) (hΛsurj : Function.Surjective (Λ p₀))
    (x : ∀ p, E p) (hx : ∀ p, x p ∈ closedBall (0 : E p) r ∧ x p ∈ (Q p).range ∧ f p (x p) = 0)
    (hx₀ : ‖x p₀‖ < r)
    (hf : ContinuousAt (fun q : P × X ↦ f q.1 (g q.1 q.2)) (p₀, (g p₀).symm (x p₀))) :
    ContinuousAt (fun p ↦ (g p).symm (x p)) p₀ := by
  set w₀ : X := (g p₀).symm (x p₀) with hw₀
  have hgw₀ : g p₀ w₀ = x p₀ := (g p₀).apply_symm_apply (x p₀)
  have hΛw₀ : Λ p₀ w₀ = 0 := by
    obtain ⟨η, hη⟩ := (hx p₀).2.1
    rw [hw₀, ← hη]
    exact hrange p₀ η
  -- a continuous right inverse of the base slice functionals
  obtain ⟨σl, hσl⟩ := (Λ p₀ : X →ₗ[ℝ] V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hΛsurj)
  let σ : V →L[ℝ] X := ⟨σl, σl.continuous_of_finiteDimensional⟩
  have hσ : ∀ v, Λ p₀ (σ v) = v := fun v ↦ LinearMap.congr_fun hσl v
  let A : P → V →L[ℝ] V := fun p ↦ (Λ p).comp σ
  have hA : ContinuousAt A p₀ := hΛ.clm_comp continuousAt_const
  have hA₀ : A p₀ = 1 := ContinuousLinearMap.ext fun v ↦ hσ v
  have hunit : ∀ᶠ p in 𝓝 p₀, IsUnit (A p) :=
    hA.eventually (Units.isOpen.mem_nhds (by rw [hA₀]; exact isUnit_one))
  have hinvA : ContinuousAt (fun p ↦ Ring.inverse (A p)) p₀ := by
    have h1 := NormedRing.inverse_continuousAt (1 : (V →L[ℝ] V)ˣ)
    rw [Units.val_one, ← hA₀] at h1
    exact h1.comp hA
  let c : P → V := fun p ↦ Ring.inverse (A p) (Λ p w₀)
  have hc : ContinuousAt c p₀ := hinvA.clm_apply (hΛ.clm_apply continuousAt_const)
  have hc₀ : c p₀ = 0 := by
    change Ring.inverse (A p₀) (Λ p₀ w₀) = 0
    rw [hΛw₀, map_zero]
  -- the corrected base zero lies in the slice at nearby parameters
  let w : P → X := fun p ↦ w₀ - σ (c p)
  have hw : ContinuousAt w p₀ := continuousAt_const.sub (σ.continuous.continuousAt.comp hc)
  have hw₀' : w p₀ = w₀ := by
    change w₀ - σ (c p₀) = w₀
    rw [hc₀, map_zero, sub_zero]
  have hwker : ∀ᶠ p in 𝓝 p₀, Λ p (w p) = 0 := by
    filter_upwards [hunit] with p hp
    have h1 : Λ p (σ (c p)) = (A p * Ring.inverse (A p)) (Λ p w₀) := rfl
    change Λ p (w₀ - σ (c p)) = 0
    rw [map_sub, h1, Ring.mul_inverse_cancel _ hp, one_apply_eq_self, sub_self]
  -- it is in the Newton ball
  have hread : ContinuousAt (fun p ↦ reader p (w p)) p₀ := hreaderc.clm_apply hw
  have hnorm₀ : ‖reader p₀ (w p₀)‖ < r := by
    rw [← hreader, hw₀', hgw₀]
    exact hx₀
  have hball : ∀ᶠ p in 𝓝 p₀, g p (w p) ∈ closedBall (0 : E p) r := by
    have hn : ContinuousAt (fun p ↦ ‖reader p (w p)‖) p₀ := hread.norm
    filter_upwards [hn.eventually (gt_mem_nhds hnorm₀)] with p hp
    rw [mem_closedBall_zero_iff, hreader]
    exact hp.le
  -- the equation at the corrected base zero tends to zero
  have hft : Tendsto (fun p ↦ f p (g p (w p))) (𝓝 p₀) (𝓝 0) := by
    have hpair : ContinuousAt (fun p ↦ (p, w p)) p₀ := continuousAt_id.prodMk hw
    have h := ContinuousAt.comp_of_eq hf hpair (by rw [hw₀'])
    have h0 : f p₀ (g p₀ w₀) = 0 := by rw [hgw₀]; exact (hx p₀).2.2
    have h' := h.tendsto
    simp only [Function.comp_def, hw₀', h0] at h'
    exact h'
  -- the a-posteriori estimate, carried to the fixed space
  have hest : ∀ᶠ p in 𝓝 p₀,
      ‖(g p).symm (x p) - w₀‖ ≤ K * (2 * B * ‖f p (g p (w p))‖) + ‖w p - w₀‖ := by
    filter_upwards [hinv, hwker, hball] with p hpK hpker hpball
    have hzQ := hslice p (w p) hpker
    have h1 := norm_sub_le_of_sliceZero (f p) (D p) (Q p) hB hC (hDQ p) (hQ p) (hquadratic p)
      hsmall (hx p).1 (hx p).2.1 (hx p).2.2 hpball hzQ
    have hsplit : (g p).symm (x p) - w₀ = (g p).symm (x p - g p (w p)) + (w p - w₀) := by
      rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    calc ‖(g p).symm (x p - g p (w p))‖
        = ‖((g p).symm : E p →L[ℝ] X) (x p - g p (w p))‖ := rfl
      _ ≤ ‖((g p).symm : E p →L[ℝ] X)‖ * ‖x p - g p (w p)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (2 * B * ‖f p (g p (w p))‖) :=
          mul_le_mul hpK h1 (norm_nonneg _) ((norm_nonneg _).trans hpK)
  have hlim : Tendsto (fun p ↦ K * (2 * B * ‖f p (g p (w p))‖) + ‖w p - w₀‖) (𝓝 p₀) (𝓝 0) := by
    have h1 : Tendsto (fun p ↦ ‖f p (g p (w p))‖) (𝓝 p₀) (𝓝 0) := by
      simpa only [norm_zero] using hft.norm
    have h2 : Tendsto (fun p ↦ ‖w p - w₀‖) (𝓝 p₀) (𝓝 0) := by
      have h := hw.tendsto
      rw [hw₀'] at h
      exact (tendsto_iff_norm_sub_tendsto_zero.mp h)
    have h3 := ((h1.const_mul (2 * B)).const_mul K).add h2
    simpa only [mul_zero, add_zero] using h3
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hest hlim

end JainFirst.Unconditional.TrineCoherentCorrections
