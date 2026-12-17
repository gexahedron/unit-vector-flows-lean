module

public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# The uniform converse trace radius (generic core)

Blueprint action `continuation-maps--breaking-boundary-traces` (lane `continuation_breaking_traces`).

A fibre map `f` whose ambient readout is a FIXED smooth family `readout (φ, ·)` over a compact set of
features `φ ∈ K` (injective vertical derivative at the centre), which maps a plane `Q` of the brane's
dimension into the brane (the forward boundary condition), is injective with injective derivative on a
ball of a fixed radius `r₀`, and whose centre lies in a fixed compact set `Kb` of the brane, reads
every point of the brane near its centre back into `Q`. The radius `r` depends only on
`(readout, K, the brane, Kb, r₀)`: it is the same for every such fibre map
(`exists_uniform_traceRadius`). This is the converse of the forward boundary condition; it is
proved, not assumed.

* `exists_readout_bounds`: uniform lower and upper bounds `c‖q‖ ≤ ‖Φ(φ,q) − Φ(φ,0)‖ ≤ L‖q‖`
  (mean value inequality, as the published `exists_compact_fiberDerivative_radius`);
* `exists_uniform_join`: two points of a locally connected space, one in a compact set, whose images
  under an inducing map into a metric space are close, lie in a preconnected set of small image
  (Lebesgue number of the connected components of the pulled-back balls);
* `subset_image_plane_of_isPreconnected`: a preconnected subset of the brane through the centre on
  which the fibre coordinate is a priori small lies in the image of the plane (relatively clopen:
  open by `spatialFiberBoundary_image_mem_nhdsWithin`, closed by compactness).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ## Uniform bounds of a fixed readout over a compact set of features -/

section Readout

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Uniform readout bounds.** A smooth family with injective vertical derivative at the centre of
every point of a compact set of features has one radius and two constants `c, L > 0` with
`c‖q‖ ≤ ‖Φ(φ, q) − Φ(φ, 0)‖ ≤ L‖q‖` for every feature of the compact set and every `q` in the ball. -/
theorem exists_readout_bounds (Φ : Z × V → W) (hΦ : ContDiff ℝ ∞ Φ) {K : Set Z} (hK : IsCompact K)
    (hi : ∀ z ∈ K, Injective ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inr ℝ Z V))) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L > (0 : ℝ), ∀ z ∈ K, ∀ q ∈ ball (0 : V) r,
      c * ‖q‖ ≤ ‖Φ (z, q) - Φ (z, 0)‖ ∧ ‖Φ (z, q) - Φ (z, 0)‖ ≤ L * ‖q‖ := by
  let A : Z × V → V →L[ℝ] W := fun p ↦ (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ Z V)
  have hA : Continuous A := (hΦ.continuous_fderiv (by simp)).clm_comp continuous_const
  let A₀ (z : Z) : V →L[ℝ] W := A (z, 0)
  have hA₀ : ContinuousOn A₀ K := (hA.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨B, hB, hnorm⟩ := exists_norm_bounds_of_compact_injective_family hK A₀ hA₀ hi
  let ε : ℝ := (2 * B)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hBε : B * ε = 1 / 2 := by
    dsimp only [ε]
    field_simp
  let S : Set (Z × V) := K ×ˢ closedBall 0 1
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hu := hS.uniformContinuousOn_of_continuous hA.continuousOn
  obtain ⟨κ, hκ, hsmall⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  let r : ℝ := min κ 1
  have hr : 0 < r := lt_min hκ one_pos
  have hd (z : Z) (hz : z ∈ K) (v : V) (hv : v ∈ ball (0 : V) r) :
      ‖A (z, v) - A (z, 0)‖ ≤ ε := by
    have hm : ‖v‖ < r := by simpa only [mem_ball, dist_zero_right] using hv
    have hv₁ : v ∈ closedBall (0 : V) 1 :=
      mem_closedBall.2 (by rw [dist_zero_right]; exact (hm.trans_le (min_le_right _ _)).le)
    have hzero : (0 : V) ∈ closedBall 0 1 := mem_closedBall_self one_pos.le
    have hdist : dist (z, v) (z, (0 : V)) < κ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact hm.trans_le (min_le_left _ _)
    exact (by simpa only [dist_eq_norm] using
      (hsmall (z, v) ⟨hz, hv₁⟩ (z, 0) ⟨hz, hzero⟩ hdist).le)
  refine ⟨r, hr, ε, hε, B + ε, by positivity, fun z hz q hq ↦ ?_⟩
  let g (v : V) := Φ (z, v) - A (z, 0) v
  have hg (v : V) : HasFDerivAt g (A (z, v) - A (z, 0)) v :=
    (((hΦ.differentiable (by simp) (z, v)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right z v))).sub (A (z, 0)).hasFDerivAt
  have hmv := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ ↦ (hg v).differentiableAt)
    (fun v hv ↦ by rw [(hg v).fderiv]; exact hd z hz v hv) (mem_ball_self hr) hq
  have hgq : g q - g 0 = (Φ (z, q) - Φ (z, 0)) - A (z, 0) q := by
    simp only [g, map_zero, sub_zero]
    abel
  rw [hgq, sub_zero] at hmv
  set Δ := Φ (z, q) - Φ (z, 0)
  set a := A (z, 0) q
  have h₁ : ‖a‖ ≤ ‖Δ‖ + ‖Δ - a‖ := by
    calc ‖a‖ = ‖Δ - (Δ - a)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖Δ‖ + ‖Δ - a‖ := norm_sub_le _ _
  have h₂ : ‖Δ‖ ≤ ‖a‖ + ‖Δ - a‖ := by
    calc ‖Δ‖ = ‖a + (Δ - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖Δ - a‖ := norm_add_le _ _
  obtain ⟨hup, hlow⟩ := hnorm z hz q
  change ‖A (z, 0) q‖ ≤ B * ‖q‖ at hup
  change ‖q‖ ≤ B * ‖A (z, 0) q‖ at hlow
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  refine ⟨?_, ?_⟩
  · have h3 : ‖q‖ ≤ B * ‖Δ‖ + B * ε * ‖q‖ := by
      calc ‖q‖ ≤ B * ‖a‖ := hlow
        _ ≤ B * (‖Δ‖ + ε * ‖q‖) := mul_le_mul_of_nonneg_left (h₁.trans (by linarith)) hB.le
        _ = B * ‖Δ‖ + B * ε * ‖q‖ := by ring
    rw [hBε] at h3
    have h4 : ‖q‖ ≤ 2 * B * ‖Δ‖ := by linarith
    calc ε * ‖q‖ ≤ ε * (2 * B * ‖Δ‖) := mul_le_mul_of_nonneg_left h4 hε.le
      _ = ‖Δ‖ := by
        dsimp only [ε]
        field_simp
  · calc ‖Δ‖ ≤ ‖a‖ + ‖Δ - a‖ := h₂
      _ ≤ B * ‖q‖ + ε * ‖q‖ := add_le_add hup hmv
      _ = (B + ε) * ‖q‖ := by ring

end Readout

/-! ## Uniform joining near a compact set -/

section Join

/-- **Uniform joining near a compact set.** For an inducing map `g` from a locally connected space
into a metric space and a compact set `Kz`, for every `θ > 0` there is `η > 0` such that any point
`a ∈ Kz` and any point `b` with `dist (g a) (g b) < η` lie in one preconnected set whose image stays
within `θ` of `g a`. -/
theorem exists_uniform_join {Z Y : Type} [TopologicalSpace Z] [LocallyConnectedSpace Z]
    [MetricSpace Y] {g : Z → Y} (hg : IsInducing g) {Kz : Set Z} (hK : IsCompact Kz) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ η > (0 : ℝ), ∀ a ∈ Kz, ∀ b : Z, dist (g a) (g b) < η →
      ∃ C : Set Z, IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ ∀ x ∈ C, dist (g x) (g a) < θ := by
  have hc : Continuous g := hg.continuous
  have hθ2 : 0 < θ / 2 := half_pos hθ
  let U (x : Kz) : Set Z := connectedComponentIn (g ⁻¹' ball (g x) (θ / 2)) x
  have hUo (x : Kz) : IsOpen (U x) := (isOpen_ball.preimage hc).connectedComponentIn
  have hxU (x : Kz) : (x : Z) ∈ U x :=
    mem_connectedComponentIn (show g x ∈ ball (g x) (θ / 2) from mem_ball_self hθ2)
  choose O hO hOU using fun x : Kz ↦ hg.isOpen_iff.1 (hUo x)
  have hcover : g '' Kz ⊆ ⋃ x : Kz, O x := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    have h : x ∈ g ⁻¹' O ⟨x, hx⟩ := by
      rw [hOU ⟨x, hx⟩]
      exact hxU ⟨x, hx⟩
    exact h
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (hK.image hc) hO hcover
  refine ⟨η, hη, fun a ha b hab ↦ ?_⟩
  obtain ⟨x, hx⟩ := hleb (g a) (mem_image_of_mem g ha)
  have haU : a ∈ U x := by
    rw [← hOU x]
    exact hx (mem_ball_self hη)
  have hbU : b ∈ U x := by
    rw [← hOU x]
    exact hx (by rw [mem_ball, dist_comm]; exact hab)
  refine ⟨U x, isPreconnected_connectedComponentIn, haU, hbU, fun y hy ↦ ?_⟩
  have h1 : dist (g y) (g x) < θ / 2 := connectedComponentIn_subset _ _ hy
  have h2 : dist (g a) (g x) < θ / 2 := connectedComponentIn_subset _ _ haU
  calc dist (g y) (g a) ≤ dist (g y) (g x) + dist (g x) (g a) := dist_triangle _ _ _
    _ < θ / 2 + θ / 2 := by rw [dist_comm (g x)]; exact add_lt_add h1 h2
    _ = θ := by ring

end Join

/-! ## The clopen step and the uniform radius -/

section Converse

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [MetricSpace M] [ChartedSpace H M]

/-- **The clopen step.** A preconnected subset `C` of the brane support through `f 0`, on which the
fibre coordinate is a priori at most `ρ / 2`, lies in the image of `Q ∩ ball 0 ρ`, when `f` maps
`Q ∩ ball 0 ρ` into the brane, `Q` has the brane's dimension and `f` is smooth with injective
derivative on the ball. -/
theorem subset_image_plane_of_isPreconnected (B : BraneData I M) [B.model.Boundaryless]
    [IsManifold B.model ∞ B.carrier] (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (f : X → M) (Q : Submodule ℝ X) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContMDiffOn 𝓘(ℝ, X) I ∞ f (ball 0 ρ))
    (hVert : ∀ q ∈ ball (0 : X) ρ, Injective (mfderiv 𝓘(ℝ, X) I f q))
    (hFwd : ∀ q ∈ (Q : Set X) ∩ ball 0 ρ, f q ∈ B.support)
    (hDim : finrank ℝ Q = finrank ℝ B.modelSpace)
    {C : Set M} (hC : IsPreconnected C) (hCB : C ⊆ B.support) (h0 : f 0 ∈ C)
    (hApriori : ∀ q ∈ ball (0 : X) ρ, f q ∈ C → ‖q‖ ≤ ρ / 2) :
    C ⊆ f '' ((Q : Set X) ∩ ball 0 ρ) := by
  have _ : FiniteDimensional ℝ B.modelSpace := B.finiteDimension
  intro y hy
  let P : Set X := (Q : Set X) ∩ closedBall 0 (ρ / 2)
  have hPρ : P ⊆ (Q : Set X) ∩ ball 0 ρ :=
    fun q hq ↦ ⟨hq.1, closedBall_subset_ball (by linarith) hq.2⟩
  have hPc : IsCompact P :=
    (isCompact_closedBall (0 : X) (ρ / 2)).inter_left (Submodule.isClosed_of_finiteDimensional Q)
  have hfc : ContinuousOn f P := hf.continuousOn.mono fun q hq ↦ (hPρ hq).2
  have hImg : IsClosed (f '' P) := (hPc.image_of_continuousOn hfc).isClosed
  have _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  let A : Set C := {z | (z : M) ∈ f '' P}
  have hAc : IsClosed A := hImg.preimage continuous_subtype_val
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨q, hqP, hqz⟩
    have hq : q ∈ (Q : Set X) ∩ ball 0 ρ := hPρ hqP
    have hN := spatialFiberBoundary_image_mem_nhdsWithin B hB f Q ρ hf hFwd hDim hq.1 hq.2
      (hVert q hq.2)
    rw [hqz] at hN
    have hz : Tendsto (Subtype.val : C → M) (𝓝 z) (𝓝[B.support] (z : M)) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun w : C ↦ hCB w.property⟩
    filter_upwards [hz.eventually_mem hN] with w hw
    obtain ⟨q', hq', hq'w⟩ := hw
    have hw' : f q' ∈ C := by rw [hq'w]; exact w.property
    exact ⟨q', ⟨hq'.1, mem_closedBall_zero_iff.2 (hApriori q' hq'.2 hw')⟩, hq'w⟩
  have hA0 : A.Nonempty :=
    ⟨⟨f 0, h0⟩, 0, ⟨Q.zero_mem, mem_closedBall_self (by linarith)⟩, rfl⟩
  have hAu : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ hA0
  have hyA : (⟨y, hy⟩ : C) ∈ A := by rw [hAu]; exact mem_univ _
  obtain ⟨q, hqP, hqy⟩ := hyA
  exact ⟨q, hPρ hqP, hqy⟩

/-- **The uniform converse trace radius.** From a fixed smooth readout over a compact set of features
`K` (injective vertical derivative at every centre), an ambient embedding `incl`, an embedded brane
`B` and a compact set `Kb` of its points, one radius `0 < r ≤ r₀` such that for EVERY fibre map `f`
read by the readout at a feature of `K` on the ball of radius `r₀`, smooth, injective and with
injective derivative there, centred in `Kb`, and mapping a plane `Q` of the brane's dimension into
the brane on that ball: every `v` of the ball of radius `r` with `f v` on the brane lies in `Q`.
The radius depends only on `(readout, K, B, Kb, r₀, incl)`, not on the fibre map. -/
theorem exists_uniform_traceRadius {F Amb : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
    (incl : M → Amb) (hincl : IsEmbedding incl)
    (B : BraneData I M) [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (readout : F × X → Amb) (hro : ContDiff ℝ ∞ readout) {K : Set F} (hK : IsCompact K)
    (hinj : ∀ φ ∈ K, Injective ((fderiv ℝ readout (φ, 0)).comp (ContinuousLinearMap.inr ℝ F X)))
    {Kb : Set M} (hKb : IsCompact Kb) (hKbB : Kb ⊆ B.support) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > (0 : ℝ), r ≤ r₀ ∧ ∀ (f : X → M) (φ : F) (Q : Submodule ℝ X), φ ∈ K →
      ContMDiffOn 𝓘(ℝ, X) I ∞ f (ball 0 r₀) →
      InjOn f (ball 0 r₀) →
      (∀ q ∈ ball (0 : X) r₀, Injective (mfderiv 𝓘(ℝ, X) I f q)) →
      (∀ q ∈ ball (0 : X) r₀, incl (f q) = readout (φ, q)) →
      f 0 ∈ Kb →
      finrank ℝ Q = finrank ℝ B.modelSpace →
      (∀ q ∈ (Q : Set X) ∩ ball 0 r₀, f q ∈ B.support) →
      ∀ v ∈ ball (0 : X) r, f v ∈ B.support → v ∈ Q := by
  obtain ⟨r₁, hr₁, c, hc, L, hL, hbd⟩ := exists_readout_bounds readout hro hK hinj
  let ρ := min r₁ r₀
  have hρ : 0 < ρ := lt_min hr₁ hr₀
  have _ : LocallyConnectedSpace B.chartSpace := B.model.toHomeomorph.locallyConnectedSpace
  have _ : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace B.chartSpace B.carrier
  let g : B.carrier → Amb := incl ∘ B.embedding
  have hg : IsInducing g := hincl.isInducing.comp hB.isEmbedding.isInducing
  let Kz : Set B.carrier := B.embedding ⁻¹' Kb
  have hKz : IsCompact Kz := hB.isEmbedding.isInducing.isCompact_preimage' hKb hKbB
  obtain ⟨η, hη, hjoin⟩ := exists_uniform_join hg hKz (θ := c * (ρ / 2)) (by positivity)
  let r := min ρ (η / (2 * L))
  have hr : 0 < r := lt_min hρ (by positivity)
  refine ⟨r, hr, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro f φ Q hφ hf hinjf hvert hread hf0 hdim hfwd v hv hfv
  have hρr₀ : ball (0 : X) ρ ⊆ ball 0 r₀ := ball_subset_ball (min_le_right _ _)
  have hρr₁ : ball (0 : X) ρ ⊆ ball 0 r₁ := ball_subset_ball (min_le_left _ _)
  have hvρ : v ∈ ball (0 : X) ρ := ball_subset_ball (min_le_left _ _) hv
  have h0 : (0 : X) ∈ ball (0 : X) r₀ := mem_ball_self hr₀
  obtain ⟨a, ha⟩ := hKbB hf0
  obtain ⟨b, hb⟩ := hfv
  have haK : a ∈ Kz := by
    change B.embedding a ∈ Kb
    rw [ha]
    exact hf0
  have hvη : ‖v‖ < η / (2 * L) :=
    mem_ball_zero_iff.mp (ball_subset_ball (min_le_right _ _) hv)
  have hdist : dist (g a) (g b) < η := by
    change dist (incl (B.embedding a)) (incl (B.embedding b)) < η
    rw [ha, hb, dist_eq_norm, hread 0 h0, hread v (hρr₀ hvρ), norm_sub_rev]
    calc ‖readout (φ, v) - readout (φ, 0)‖ ≤ L * ‖v‖ := (hbd φ hφ v (hρr₁ hvρ)).2
      _ ≤ L * (η / (2 * L)) := mul_le_mul_of_nonneg_left hvη.le hL.le
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  obtain ⟨C₀, hC₀, haC, hbC, hsmall⟩ := hjoin a haK b hdist
  let C : Set M := B.embedding '' C₀
  have hC : IsPreconnected C := hC₀.image _ hB.isEmbedding.continuous.continuousOn
  have hCB : C ⊆ B.support := image_subset_range _ _
  have h0C : f 0 ∈ C := ⟨a, haC, ha⟩
  have hvC : f v ∈ C := ⟨b, hbC, hb⟩
  have hApriori : ∀ q ∈ ball (0 : X) ρ, f q ∈ C → ‖q‖ ≤ ρ / 2 := by
    rintro q hq ⟨x, hx, hxq⟩
    have h1 := hsmall x hx
    have h2 := (hbd φ hφ q (hρr₁ hq)).1
    have h3 : ‖readout (φ, q) - readout (φ, 0)‖ = dist (g x) (g a) := by
      change _ = dist (incl (B.embedding x)) (incl (B.embedding a))
      rw [hxq, ha, dist_eq_norm, hread q (hρr₀ hq), hread 0 h0]
    rw [h3] at h2
    exact (lt_of_mul_lt_mul_left (h2.trans_lt h1) hc.le).le
  have hsub := subset_image_plane_of_isPreconnected B hB f Q hρ (hf.mono hρr₀)
    (fun q hq ↦ hvert q (hρr₀ hq)) (fun q hq ↦ hfwd q ⟨hq.1, hρr₀ hq.2⟩) hdim hC hCB h0C
    hApriori
  obtain ⟨q, hq, hqv⟩ := hsub hvC
  have hqv' : q = v := hinjf (hρr₀ hq.2) (hρr₀ hvρ) hqv
  rw [← hqv']
  exact hq.1

end Converse

end JainFirst.Unconditional.ContinuationBreakingTraces
