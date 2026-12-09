module

public import JainFirst.Unconditional.EquationPassage.Extraction
import all JainFirst.StripCompactnessRescaling
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# First-derivative bounds through a fixed smooth target transformation

The chord-flow straightening replaces a strip `f` by `z ↦ Φ (Im z, f z)` for a fixed smooth map
`Φ : ℝ × M → M`. Ambient first-derivative bounds pass to the transformed maps on every compact subset
of the window, once the maps converge locally uniformly there: near the limit value, read the maps in
one chart; the ambient map has injective differential, hence a uniform linear lower bound in the chart,
so the chart derivatives are bounded; the transformed maps are a fixed smooth function of the time
and the chart reading.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Local eventual bounds on discs of the closed strip around every point of a set, and continuity of
each term on the closed strip, give bounds uniform in the index on every compact subset of the set. -/
theorem compact_bound_of_local {P : ℕ → ℂ → ℝ} {S : Set ℂ} (hS : S ⊆ complexStrip)
    (hloc : ∀ x ∈ S, ∃ r > 0, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball x r, P n z ≤ B)
    (hcont : ∀ n, ContinuousOn (P n) complexStrip) :
    ∀ K, IsCompact K → K ⊆ S → ∃ B, ∀ n, ∀ z ∈ K, P n z ≤ B := by
  intro K hK hKS
  refine exists_bound_forall_of_eventually ?_ fun n ↦ ?_
  · choose! r hr b hb using hloc
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ ball (z : ℂ) (r z))
      (fun _ ↦ isOpen_ball)
      (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr z (hKS hz))⟩)
    refine ⟨∑ i ∈ t, |b i|, ?_⟩
    filter_upwards [(Filter.eventually_all_finset t).2 fun i _ ↦ hb i (hKS i.2)] with n hn z hz
    obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 (ht hz)
    have hsum : |b i| ≤ ∑ j ∈ t, |b j| :=
      Finset.single_le_sum (f := fun j : K ↦ |b j|) (fun j _ ↦ abs_nonneg _) hit
    exact (hn i hit z ⟨hS (hKS hz), hzi⟩).trans ((le_abs_self _).trans hsum)
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((hcont n).mono fun z hz ↦ hS (hKS hz))
    exact ⟨B, fun z hz ↦ (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hB z hz)⟩

variable {Em Hm M W : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [FiniteDimensional ℝ Em]
  [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- In the chart at `y₀`, a smooth ambient map with injective differential at `y₀` has a uniform
linear lower bound on a ball around the chart centre. -/
theorem exists_chart_lower_bound {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {y₀ : M}
    (hinj : Injective (mfderiv I 𝓘(ℝ, W) e y₀)) :
    ∃ c ρ : ℝ, 0 ≤ c ∧ 0 < ρ ∧ ball (extChartAt I y₀ y₀) ρ ⊆ (extChartAt I y₀).target ∧
      ∀ q ∈ ball (extChartAt I y₀ y₀) ρ, ∀ ξ : Em,
        ‖ξ‖ ≤ c * ‖fderiv ℝ (e ∘ (extChartAt I y₀).symm) q ξ‖ := by
  set φ := extChartAt I y₀
  set f := e ∘ φ.symm
  have hT : IsOpen φ.target := isOpen_extChartAt_target y₀
  have hf : ContDiffOn ℝ ∞ f φ.target :=
    contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))
  have hy : φ y₀ ∈ φ.target := mem_extChartAt_target y₀
  have hw : writtenInExtChartAt I 𝓘(ℝ, W) y₀ e = f := by
    funext q
    simp [writtenInExtChartAt, f, φ]
  have hA : (fderiv ℝ f (φ y₀) : Em → W) = mfderiv I 𝓘(ℝ, W) e y₀ := by
    rw [(he.mdifferentiableAt (by simp)).mfderiv_abuse, I.range_eq_univ, fderivWithin_univ, hw]
    rfl
  set A := fderiv ℝ f (φ y₀)
  have hAinj : Injective A := by
    intro ξ ζ h
    apply hinj
    have h' : (A : Em → W) ξ = (A : Em → W) ζ := h
    rw [hA] at h'
    exact h'
  obtain ⟨K, hK, hKA⟩ := LinearMap.exists_antilipschitzWith (A : Em →ₗ[ℝ] W)
    (LinearMap.ker_eq_bot.2 hAinj)
  have hlow (ξ : Em) : ‖ξ‖ ≤ (K : ℝ) * ‖A ξ‖ := by
    have h := hKA.le_mul_dist ξ 0
    simpa [dist_zero_right] using h
  have hcont : ContinuousAt (fderiv ℝ f) (φ y₀) :=
    (hf.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt (hT.mem_nhds hy)
  have hKpos : (0 : ℝ) < K := hK
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.continuousAt_iff.1 hcont (1 / (2 * K)) (by positivity)
  obtain ⟨ρ₁, hρ₁, hρ₁T⟩ := Metric.isOpen_iff.1 hT _ hy
  refine ⟨2 * K, min ρ₀ ρ₁, by positivity, lt_min hρ₀ hρ₁,
    (ball_subset_ball (min_le_right _ _)).trans hρ₁T, fun q hq ξ ↦ ?_⟩
  have hq₀ : dist q (φ y₀) < ρ₀ := lt_of_lt_of_le hq (min_le_left _ _)
  have hclose : ‖fderiv ℝ f q - A‖ < 1 / (2 * K) := by
    rw [← dist_eq_norm]
    exact hρ₀b hq₀
  have h1 : ‖A ξ‖ ≤ ‖fderiv ℝ f q ξ‖ + ‖(fderiv ℝ f q - A) ξ‖ := by
    have : A ξ = fderiv ℝ f q ξ - (fderiv ℝ f q - A) ξ := by simp
    rw [this]
    exact norm_sub_le _ _
  have h2 : ‖(fderiv ℝ f q - A) ξ‖ ≤ 1 / (2 * K) * ‖ξ‖ :=
    ((fderiv ℝ f q - A).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _))
  have h3 := hlow ξ
  have h4 : (K : ℝ) * (1 / (2 * K) * ‖ξ‖) = ‖ξ‖ / 2 := by
    field_simp
  nlinarith [norm_nonneg ξ, norm_nonneg (fderiv ℝ f q ξ)]

/-- **Local transfer.** Near a point `x` of the window, the transformed maps `g n = Φ (Im, f n)` have
eventually bounded ambient first derivatives, given locally uniform convergence of `f n` and compact
first-derivative bounds of the ambient maps `e ∘ f n`. -/
theorem eventually_transfer_bound_near {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hinj : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) e y))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    {f g : ℕ → ℂ → M} (hf : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (f n) complexStrip)
    (hgf : ∀ n, EqOn (g n) (fun z ↦ Φ (z.im, f n z)) complexStrip)
    (Z : Finset ℂ) {f₀ : ℂ → M} (hf₀ : ContinuousOn f₀ (complexStrip \ (Z : Set ℂ)))
    (hconv : TendstoLocallyUniformlyOn f f₀ atTop (complexStrip \ (Z : Set ℂ)))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ f n) complexStrip z‖ ≤ B)
    {x : ℂ} (hx : x ∈ complexStrip \ (Z : Set ℂ)) :
    ∃ r > 0, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball x r,
      ‖fderivWithin ℝ (e ∘ g n) complexStrip z‖ ≤ B := by
  set S := complexStrip \ (Z : Set ℂ)
  set y₀ := f₀ x
  set φ := extChartAt I y₀
  obtain ⟨c, ρ₁, hc, hρ₁, hρ₁T, hlow⟩ := exists_chart_lower_bound he (hinj y₀)
  -- the chart window in the target
  set O := φ.source ∩ φ ⁻¹' ball (φ y₀) (ρ₁ / 2)
  have hO : IsOpen O := (continuousOn_extChartAt y₀).isOpen_inter_preimage
    (isOpen_extChartAt_source y₀) isOpen_ball
  have hyO : y₀ ∈ O := ⟨mem_extChartAt_source y₀, mem_ball_self (half_pos hρ₁)⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO y₀ hyO
  -- the source window
  obtain ⟨ρ₂, hρ₂, hρ₂b⟩ := Metric.continuousWithinAt_iff.1 (hf₀ x hx) (ε / 2) (half_pos hε)
  obtain ⟨t, ht, hconvt⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hconv (ε / 2) (half_pos hε) x hx
  obtain ⟨ρ₃, hρ₃, hρ₃t⟩ := Metric.mem_nhdsWithin_iff.1 ht
  obtain ⟨ρ₄, hρ₄, hρ₄Z⟩ := Metric.isOpen_iff.1 Z.finite_toSet.isClosed.isOpen_compl x hx.2
  set r₀ := min ρ₂ (min ρ₃ ρ₄)
  have hr₀ : 0 < r₀ := lt_min hρ₂ (lt_min hρ₃ hρ₄)
  have hVS : complexStrip ∩ ball x r₀ ⊆ S := fun z hz ↦
    ⟨hz.1, hρ₄Z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz.2)⟩
  have hfO : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ ball x r₀, f n z ∈ O := by
    filter_upwards [hconvt] with n hn z hz
    apply hεO
    have hzS := hVS hz
    have h1 : dist (f₀ z) y₀ < ε / 2 :=
      hρ₂b hzS (lt_of_lt_of_le hz.2 (min_le_left _ _))
    have h2 : dist (f₀ z) (f n z) < ε / 2 :=
      hn z (hρ₃t ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.2, hzS⟩)
    rw [mem_ball]
    calc dist (f n z) y₀ ≤ dist (f n z) (f₀ z) + dist (f₀ z) y₀ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) h1
      _ = ε := add_halves ε
  -- the first-derivative bound of the original maps near `x`
  set K₁ := complexStrip ∩ closedBall x (r₀ / 2)
  have hK₁ : IsCompact K₁ := (isCompact_closedBall x _).of_isClosed_subset
    (isClosed_complexStrip.inter isClosed_closedBall) inter_subset_right
  have hK₁S : K₁ ⊆ S := fun z hz ↦ hVS ⟨hz.1, closedBall_subset_ball (half_lt_self hr₀) hz.2⟩
  obtain ⟨B₁, hB₁⟩ := hgrad K₁ hK₁ hK₁S
  -- the transformation read in the chart
  set H : ℝ × Em → W := fun q ↦ e (Φ (q.1, φ.symm q.2))
  have hT : IsOpen φ.target := isOpen_extChartAt_target y₀
  have hH : ContDiffOn ℝ ∞ H ((univ : Set ℝ) ×ˢ φ.target) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × Em) (𝓘(ℝ).prod I) ∞ (fun q : ℝ × Em ↦ (q.1, φ.symm q.2))
        ((univ : Set ℝ) ×ˢ φ.target) := by
      have hfst : ContMDiff 𝓘(ℝ, ℝ × Em) 𝓘(ℝ) ∞ (Prod.fst : ℝ × Em → ℝ) := contDiff_fst.contMDiff
      have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × Em) I ∞ (fun q : ℝ × Em ↦ φ.symm q.2)
          ((univ : Set ℝ) ×ˢ φ.target) :=
        (contMDiffOn_extChartAt_symm y₀).comp contDiff_snd.contMDiff.contMDiffOn
          (fun q hq ↦ hq.2)
      exact hfst.contMDiffOn.prodMk hsnd
    exact contMDiffOn_iff_contDiffOn.1 ((he.comp hΦ).comp_contMDiffOn h1)
  have hHo : IsOpen ((univ : Set ℝ) ×ˢ φ.target) := isOpen_univ.prod hT
  set C := Icc (0 : ℝ) 1 ×ˢ closedBall (φ y₀) (ρ₁ / 2)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hCT : C ⊆ (univ : Set ℝ) ×ˢ φ.target := fun q hq ↦
    ⟨mem_univ _, hρ₁T (closedBall_subset_ball (half_lt_self hρ₁) hq.2)⟩
  obtain ⟨MH, hMH⟩ := hC.exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hHo (by simp)).mono hCT)
  refine ⟨r₀ / 2, half_pos hr₀, MH * (1 + c * |B₁|), ?_⟩
  filter_upwards [hfO] with n hn z hz
  have hzV : z ∈ complexStrip ∩ ball x r₀ := ⟨hz.1, ball_subset_ball (half_le_self hr₀.le) hz.2⟩
  have hzK : z ∈ K₁ := ⟨hz.1, ball_subset_closedBall hz.2⟩
  have hV : complexStrip ∩ ball x r₀ ∈ 𝓝[complexStrip] z :=
    inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hzV.2)
  have huniq : UniqueDiffWithinAt ℝ complexStrip z :=
    JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip z hz.1
  set ψ : ℂ → Em := φ ∘ f n
  have hψ : DifferentiableWithinAt ℝ ψ complexStrip z := by
    have hsrc : f n z ∈ (chartAt Hm y₀).source := by
      rw [← extChartAt_source (I := I)]
      exact (hn z hzV).1
    have hm : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Em) ∞ ψ complexStrip z :=
      (contMDiffAt_extChartAt' hsrc).comp_contMDiffWithinAt z (hf n z hz.1)
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 hm).differentiableWithinAt (by simp)
  have hψz : ψ z ∈ ball (φ y₀) (ρ₁ / 2) := (hn z hzV).2
  have hψT : ψ z ∈ φ.target := hρ₁T (ball_subset_ball (half_le_self hρ₁.le) hψz)
  -- the chart derivative is bounded
  have hfd : DifferentiableAt ℝ (e ∘ φ.symm) (ψ z) := by
    have hm := contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))
    exact (hm.contDiffAt (hT.mem_nhds hψT)).differentiableAt (by simp)
  have hEq1 : e ∘ f n =ᶠ[𝓝[complexStrip] z] (e ∘ φ.symm) ∘ ψ := by
    filter_upwards [hV] with z' hz'
    change e (f n z') = e (φ.symm (φ (f n z')))
    rw [φ.left_inv (hn z' hz').1]
  have hEq1z : (e ∘ f n) z = ((e ∘ φ.symm) ∘ ψ) z := by
    change e (f n z) = e (φ.symm (φ (f n z)))
    rw [φ.left_inv (hn z hzV).1]
  have hD1 : fderivWithin ℝ (e ∘ f n) complexStrip z =
      (fderiv ℝ (e ∘ φ.symm) (ψ z)).comp (fderivWithin ℝ ψ complexStrip z) := by
    rw [hEq1.fderivWithin_eq hEq1z]
    exact fderiv_comp_fderivWithin z hfd hψ huniq
  have hB1nn : 0 ≤ |B₁| := abs_nonneg _
  have hψbound : ‖fderivWithin ℝ ψ complexStrip z‖ ≤ c * |B₁| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc hB1nn) fun h ↦ ?_
    have h1 := hlow (ψ z) (ball_subset_ball (half_le_self hρ₁.le) hψz)
      (fderivWithin ℝ ψ complexStrip z h)
    have h2 : fderiv ℝ (e ∘ φ.symm) (ψ z) (fderivWithin ℝ ψ complexStrip z h) =
        fderivWithin ℝ (e ∘ f n) complexStrip z h := by
      rw [hD1]; rfl
    rw [h2] at h1
    have h3 : ‖fderivWithin ℝ (e ∘ f n) complexStrip z h‖ ≤ |B₁| * ‖h‖ :=
      ((fderivWithin ℝ (e ∘ f n) complexStrip z).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right ((hB₁ n z hzK).trans (le_abs_self _)) (norm_nonneg _))
    calc ‖fderivWithin ℝ ψ complexStrip z h‖ ≤ c * ‖fderivWithin ℝ (e ∘ f n) complexStrip z h‖ := h1
      _ ≤ c * (|B₁| * ‖h‖) := mul_le_mul_of_nonneg_left h3 hc
      _ = c * |B₁| * ‖h‖ := by ring
  -- the transformed maps through the chart
  set χ : ℂ → ℝ × Em := fun z' ↦ (z'.im, ψ z')
  have hχ : DifferentiableWithinAt ℝ χ complexStrip z :=
    (Complex.imCLM.differentiable.differentiableAt.differentiableWithinAt).prodMk hψ
  have hχz : χ z ∈ C := ⟨hz.1, ball_subset_closedBall hψz⟩
  have hHd : DifferentiableAt ℝ H (χ z) :=
    (hH.contDiffAt (hHo.mem_nhds (hCT hχz))).differentiableAt (by simp)
  have hEq2 : e ∘ g n =ᶠ[𝓝[complexStrip] z] H ∘ χ := by
    filter_upwards [hV] with z' hz'
    change e (g n z') = e (Φ (z'.im, φ.symm (φ (f n z'))))
    rw [φ.left_inv (hn z' hz').1, hgf n hz'.1]
  have hEq2z : (e ∘ g n) z = (H ∘ χ) z := by
    change e (g n z) = e (Φ (z.im, φ.symm (φ (f n z))))
    rw [φ.left_inv (hn z hzV).1, hgf n hz.1]
  have hD2 : fderivWithin ℝ (e ∘ g n) complexStrip z =
      (fderiv ℝ H (χ z)).comp (fderivWithin ℝ χ complexStrip z) := by
    rw [hEq2.fderivWithin_eq hEq2z]
    exact fderiv_comp_fderivWithin z hHd hχ huniq
  have hχd : fderivWithin ℝ χ complexStrip z =
      (Complex.imCLM : ℂ →L[ℝ] ℝ).prod (fderivWithin ℝ ψ complexStrip z) := by
    have h := DifferentiableWithinAt.fderivWithin_prodMk
      (Complex.imCLM.differentiable.differentiableAt.differentiableWithinAt
        (s := complexStrip) (x := z)) hψ huniq
    rw [Complex.imCLM.fderivWithin huniq] at h
    exact h
  have hχn : ‖fderivWithin ℝ χ complexStrip z‖ ≤ 1 + c * |B₁| := by
    rw [hχd, ContinuousLinearMap.opNorm_prod, Prod.norm_def, Complex.imCLM_norm]
    exact max_le (le_add_of_nonneg_right (mul_nonneg hc hB1nn))
      (hψbound.trans (le_add_of_nonneg_left zero_le_one))
  rw [hD2]
  have hMHz : ‖fderiv ℝ H (χ z)‖ ≤ MH := hMH (χ z) hχz
  calc ‖(fderiv ℝ H (χ z)).comp (fderivWithin ℝ χ complexStrip z)‖
      ≤ ‖fderiv ℝ H (χ z)‖ * ‖fderivWithin ℝ χ complexStrip z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ MH * (1 + c * |B₁|) :=
        mul_le_mul hMHz hχn (norm_nonneg _) ((norm_nonneg _).trans hMHz)

/-- **Compact transfer.** The transformed maps have ambient first derivatives bounded uniformly in the
index on every compact subset of the window. -/
theorem compact_gradient_bound_transfer {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hinj : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) e y))
    {Φ : ℝ × M → M} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ Φ)
    {f g : ℕ → ℂ → M} (hf : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (f n) complexStrip)
    (hg : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (g n) complexStrip)
    (hgf : ∀ n, EqOn (g n) (fun z ↦ Φ (z.im, f n z)) complexStrip)
    (Z : Finset ℂ) {f₀ : ℂ → M} (hf₀ : ContinuousOn f₀ (complexStrip \ (Z : Set ℂ)))
    (hconv : TendstoLocallyUniformlyOn f f₀ atTop (complexStrip \ (Z : Set ℂ)))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ f n) complexStrip z‖ ≤ B) :
    ∀ K, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ g n) complexStrip z‖ ≤ B := by
  refine compact_bound_of_local (P := fun n z ↦ ‖fderivWithin ℝ (e ∘ g n) complexStrip z‖)
    sdiff_subset (fun x hx ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨r, hr, B, hB⟩ := eventually_transfer_bound_near he hinj hΦ hf hgf Z hf₀ hconv hgrad hx
    exact ⟨r, hr, B, hB⟩
  · have h1 : ContDiffOn ℝ ∞ (e ∘ g n) complexStrip :=
      contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (hg n))
    exact (h1.continuousOn_fderivWithin
      JainFirst.Unconditional.Extraction.uniqueDiffOn_complexStrip (by simp)).norm

end JainFirst.Unconditional.EquationPassage
