module

public import JainFirst.HigherJetHalfPlaneCoordinates
public import JainFirst.HigherJetCanonicalTransport
public import JainFirst.UniformEllipticCoordinates
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Local manifold half-plane jets from embedded gradient bounds

Common smooth adapted charts, a local retraction and the localized half-plane estimate
transport an embedded first-derivative bound to all canonical target-chart jets.
The relative source window is selected before the derivative order.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

private def finiteChart {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    PartialDiffeomorph I 𝓘(ℝ, V) M V 3 :=
  { ψ.toOpenPartialHomeomorph with
    contMDiffOn_toFun := ψ.contMDiffOn.of_le (by simp)
    contMDiffOn_invFun := ψ.symm.contMDiffOn.of_le (by simp) }

private theorem shift_convergence {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {f : ℕ → E → V} {f₀ : E → V}
    {x : E} (h : TendstoContDiffAt ℝ k f f₀ atTop x) (N : ℕ) :
    TendstoContDiffAt ℝ k (fun n => f (n + N)) f₀ atTop x := by
  have hs : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  exact tendstoContDiffAt_iff.2 fun j hj =>
    (h.tendsto_iteratedFDeriv hj).comp (hs.tendsto_atTop.prodMap tendsto_id)

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem mem_smoothTransition_source (p : M)
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, F × F) M (F × F) ∞)
    (hψ : ψ.source ⊆ (extChartAt Iₘ p).source) {y : F × F} (hy : y ∈ ψ.target) :
    y ∈ (smoothChartTransition p ψ).source := by
  change y ∈ (ψ.symm.trans (extChartPartialDiffeomorph Iₘ ∞ p)).source
  rw [PartialDiffeomorph.trans_source]
  refine ⟨hy, ?_⟩
  rw [extChartPartialDiffeomorph_source, (isOpen_extChartAt_target p).interior_eq]
  exact ⟨hψ (ψ.symm.map_source hy),
    (extChartAt Iₘ p).map_source (hψ (ψ.symm.map_source hy))⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Iₘ.Boundaryless] in
private theorem transition_apply (p : M)
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, F × F) M (F × F) ∞) :
    ⇑(smoothChartTransition p ψ) = extChartAt Iₘ p ∘ ψ.symm := by
  rw [smoothChartTransition, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Iₘ.Boundaryless] in
private theorem transition_symm_apply (p : M)
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, F × F) M (F × F) ∞) :
    ⇑(smoothChartTransition p ψ).symm = ψ ∘ (extChartAt Iₘ p).symm := by
  rw [smoothChartTransition, PartialDiffeomorph.coe_trans_symm]
  funext z
  exact congrArg ψ (extChartPartialDiffeomorph_symm_apply Iₘ ∞ p z)

/-- Uniform convergence of values at a real boundary point and compact embedded
first-derivative bounds give all-order canonical chart bounds on one relative window.
The structure family is arbitrary smooth and tame at its limit. -/
theorem exists_local_halfPlane_jets_of_embedded_gradient
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0) (a : N)
    {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (boundaryHalfPlane ∩ Ω))
    (hCR : ∀ n, ∀ z ∈ boundaryHalfPlane ∩ Ω,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ n, ∀ z ∈ Ω, z.im = 0 → u n z ∈ range i)
    (hconv : ∀ k : ℕ, ∀ y ∈ (extChartAt Iₘ (i a)).target,
      TendstoContDiffAt ℝ k (fun n => (J n).inChart (i a)) (J₀.inChart (i a)) atTop y)
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C)
    (hlim : Tendsto (fun p : ℕ × ℂ => e (u p.1 p.2))
      (atTop ×ˢ 𝓝[boundaryHalfPlane ∩ Ω] x) (𝓝 (e (i a)))) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ boundaryHalfPlane ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (extChartAt Iₘ (i a) ∘ u n) boundaryHalfPlane z‖ ≤ B := by
  let HP := boundaryHalfPlane
  let D := HP ∩ Ω
  have hxD : x ∈ D := ⟨hx₀.ge, hx⟩
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_setOfPred_le_im 0).inter hΩ
  have hF (n : ℕ) : ContDiffOn ℝ 2 (e ∘ u n) D := contMDiffOn_iff_contDiffOn.mp
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num)))
  obtain ⟨ψ₀, ψ, S, T, had₀, hpψ₀, hsrc₀, hS, hpS, hSχ, hSm₀,
    hT, hpT, hT₀, hψ, ha, hb⟩ := exists_converging_smooth_adaptedCharts hL hJ₀ a hconv
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hψ
  let θ (n : ℕ) := ψ (n + N₀)
  let v (n : ℕ) := u (n + N₀)
  let A (n : ℕ) := (J (n + N₀)).chartPushforward (θ n).toOpenPartialHomeomorph
  let A₀ := J₀.chartPushforward ψ₀.toOpenPartialHomeomorph
  have hθ (n : ℕ) := hN₀ (n + N₀) (Nat.le_add_left _ _)
  have has (k : ℕ) (y : F × F) (hy : y ∈ T) : TendstoContDiffAt ℝ k
      (fun n ↦ extChartAt Iₘ (i a) ∘ (θ n).symm)
      (extChartAt Iₘ (i a) ∘ ψ₀.symm) atTop y := shift_convergence (ha k y hy) N₀
  have hbs (k : ℕ) (y : E) (hy : y ∈ S) : TendstoContDiffAt ℝ k
      (fun n ↦ θ n ∘ (extChartAt Iₘ (i a)).symm)
      (ψ₀ ∘ (extChartAt Iₘ (i a)).symm) atTop y := shift_convergence (hb k y hy) N₀
  obtain ⟨Q, q, q₀, hQ, hpQ, hq, hq₀, hbsm, hqc, hqcp, hqconv, hbconv⟩ :=
    exists_retraction_coordinates he he' (i a) (finiteChart ψ₀)
      (fun n => finiteChart (θ n)) hS hpS hSχ
      (fun n ↦ (hθ n).2.2.2.2.2) hSm₀ (fun n ↦ (hθ n).2.2.1) hsrc₀
      hT hpT (fun n ↦ (hθ n).2.2.2.2.1) hT₀ (has 3) (hbs 3)
  have hs₀ : StrictMono (fun n : ℕ ↦ n + N₀) := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hvlim : Tendsto (fun p : ℕ × ℂ ↦ e (v p.1 p.2))
      (atTop ×ˢ 𝓝[D] x) (𝓝 (e (i a))) :=
    hlim.comp (hs₀.tendsto_atTop.prodMap tendsto_id)
  let g (n : ℕ) := θ n ∘ v n
  have hgval : Tendsto (fun p : ℕ × ℂ ↦ g p.1 p.2)
      (atTop ×ˢ 𝓝[D] x) (𝓝 (ψ₀ (i a))) := by
    have h := hqconv.tendsto.comp (tendsto_fst.prodMk hvlim)
    rw [hqcp] at h
    apply h.congr'
    filter_upwards [hvlim.eventually (hQ.mem_nhds hpQ)] with p hp
    exact (hqc p.1 (v p.1 p.2) hp).2
  let χ := extChartAt Iₘ (i a)
  let a₀ := χ ∘ ψ₀.symm
  have hχ : ContMDiffOn Iₘ 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using
      (contMDiffOn_extChartAt (I := Iₘ) (x := i a))
  have ha₀ : ContDiffOn ℝ ∞ a₀ T := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (ψ₀.symm.contMDiffOn.mono hT₀)
      (fun y hy => hsrc₀ (ψ₀.symm.map_source (hT₀ hy))))
  let U := T ∩ a₀ ⁻¹' S
  have hU : IsOpen U := ha₀.continuousOn.isOpen_inter_preimage hT hS
  have hcenter : a₀ (ψ₀ (i a)) = χ (i a) := congrArg χ (ψ₀.left_inv hpψ₀)
  have hpU : ψ₀ (i a) ∈ U := ⟨hpT, by simpa only [mem_preimage, hcenter] using hpS⟩
  have hAc (k : ℕ) (y : F × F) (hy : y ∈ U) :
      TendstoContDiffAt ℝ k A A₀ atTop y := by
    have hm₀ := mem_smoothTransition_source (i a) ψ₀ hsrc₀ (hT₀ hy.1)
    apply tendstoContDiffAt_smooth_chartPushforward hm₀
      (by
        filter_upwards [tendsto_snd.eventually (hU.mem_nhds hy)] with p hp
        exact mem_smoothTransition_source (i a) (θ p.1) (hθ p.1).2.2.1
          ((hθ p.1).2.2.2.2.1 hp.1))
      ?_ ?_ ?_
    · simpa only [transition_apply] using has (k + 1) y hy.1
    · simpa only [transition_apply, transition_symm_apply] using hbs (k + 1) (a₀ y) hy.2
    · simpa only [transition_apply] using shift_convergence
        (hconv k (a₀ y) (χ.map_source (hsrc₀ (ψ₀.symm.map_source (hT₀ hy.1))))) N₀
  have hAs (n : ℕ) : ContDiffOn ℝ ∞ (A n) U :=
    ((J (n + N₀)).contDiffOn_chartPushforward (θ n).contMDiffOn
      (θ n).symm.contMDiffOn).mono (inter_subset_left.trans (hθ n).2.2.2.2.1)
  have hAs₀ : ContDiffOn ℝ ∞ A₀ U :=
    (J₀.contDiffOn_chartPushforward ψ₀.contMDiffOn ψ₀.symm.contMDiffOn).mono
      (inter_subset_left.trans hT₀)
  obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.1 hU _ hpU
  let c := t / 2
  have hc : 0 < c := half_pos ht
  have hcU : closedBall (ψ₀ (i a)) c ⊆ U := (closedBall_subset_ball (half_lt_self ht)).trans htU
  let Dq := ‖fderiv ℝ q₀ (e (i a))‖ + 1
  have hqD : Tendsto (fun p : ℕ × ℂ => fderiv ℝ (q p.1) (e (v p.1 p.2)))
      (atTop ×ˢ 𝓝[D] x) (𝓝 (fderiv ℝ q₀ (e (i a)))) :=
    (hqconv.tendsto_fderiv (by decide)).comp (tendsto_fst.prodMk hvlim)
  have hnear : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝[D] x,
      e (v p.1 p.2) ∈ Q ∧ g p.1 p.2 ∈ ball (ψ₀ (i a)) c ∧
        ‖fderiv ℝ (q p.1) (e (v p.1 p.2))‖ ≤ Dq := by
    filter_upwards [hvlim.eventually (hQ.mem_nhds hpQ),
      hgval.eventually (ball_mem_nhds _ hc),
      hqD.norm.eventually (gt_mem_nhds (lt_add_one _))] with p hp hpg hpd
    exact ⟨hp, hpg, hpd.le⟩
  obtain ⟨P, hP, V, hV, hlocal⟩ := eventually_prod_iff.1 hnear
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hP
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  let ρ := min r s / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hs)
  let Ω' : TopologicalSpace.Opens ℂ := ⟨ball x ρ, isOpen_ball⟩
  let S' := (Ω' : Set ℂ) ∩ HP
  have hS' : UniqueDiffOn ℝ S' := by
    change UniqueDiffOn ℝ (ball x ρ ∩ HP)
    rw [inter_comm]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hsub : S' ⊆ D := fun z hz => ⟨hz.2, hsΩ
    (ball_subset_ball ((half_le_self (lt_min hr hs).le).trans (min_le_right _ _)) hz.1)⟩
  have hl (n : ℕ) (z : ℂ) (hz : z ∈ S') :
      e (v (n + N₁) z) ∈ Q ∧ g (n + N₁) z ∈ ball (ψ₀ (i a)) c ∧
        ‖fderiv ℝ (q (n + N₁)) (e (v (n + N₁) z))‖ ≤ Dq := by
    apply hlocal (hN₁ _ (Nat.le_add_left _ _))
    exact hrV ⟨ball_subset_ball
      ((half_le_self (lt_min hr hs).le).trans (min_le_left _ _)) hz.1, hsub hz⟩
  have hsrc (n : ℕ) : MapsTo (v (n + N₁)) S' (θ (n + N₁)).source :=
    fun z hz => (hqc _ _ (hl n z hz).1).1
  have hgm (n : ℕ) : MapsTo (g (n + N₁)) S' (closedBall (ψ₀ (i a)) c) :=
    fun z hz => ball_subset_closedBall (hl n z hz).2.1
  have hgsm (n : ℕ) : ContDiffOn ℝ ∞ (g (n + N₁)) S' :=
    contMDiffOn_iff_contDiffOn.1
      ((θ (n + N₁)).contMDiffOn.comp ((hu _).mono hsub) (hsrc n))
  have hbig : IsCompact (HP ∩ closedBall x ρ) := (isCompact_closedBall x ρ).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) inter_subset_right
  have hbigD : HP ∩ closedBall x ρ ⊆ D := fun z hz => ⟨hz.1, hsΩ
    (closedBall_subset_ball
      ((half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)) hz.2)⟩
  obtain ⟨C, hC⟩ := hbd _ hbig hbigD
  have hggrad (n : ℕ) (z : ℂ) (hz : z ∈ S') :
      ‖fderivWithin ℝ (g (n + N₁)) S' z‖ ≤ Dq * |C| := by
    have heq : EqOn (g (n + N₁)) (q (n + N₁) ∘ (e ∘ v (n + N₁))) S' :=
      fun y hy => (hqc _ _ (hl n y hy).1).2.symm
    rw [fderivWithin_congr' heq hz, fderivWithin_comp z
      (((hq _).contDiffAt (hQ.mem_nhds (hl n z hz).1)).differentiableAt
        (by norm_num)).differentiableWithinAt
      (((hF _).mono hsub).differentiableOn (by norm_num) z hz)
      (mapsTo_univ _ _) (hS' z hz), fderivWithin_univ]
    apply (opNorm_comp_le _ _).trans
    apply mul_le_mul (hl n z hz).2.2 _ (norm_nonneg _) (by dsimp [Dq]; positivity)
    change ‖fderivWithin ℝ (e ∘ v (n + N₁)) (ball x ρ ∩ HP) z‖ ≤ |C|
    rw [inter_comm, fderivWithin_inter (isOpen_ball.mem_nhds hz.1)]
    exact (hC _ z ⟨hz.2, ball_subset_closedBall hz.1⟩).trans (le_abs_self _)
  have hcrg (n : ℕ) := smooth_chart_cauchyRiemann (θ (n + N₁))
    (J ((n + N₁) + N₀)) hS' ((hu _).mono hsub) (hsrc n) (fun z hz => by
      have hd : mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v (n + N₁)) S' z =
          mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v (n + N₁)) HP z := by
        change mfderivWithin _ _ _ (ball x ρ ∩ HP) z = _
        rw [inter_comm, mfderivWithin_inter (isOpen_ball.mem_nhds hz.1)]
      rw [hd]
      exact hCR _ z (hsub hz))
  let K := HP ∩ closedBall x (ρ / 2)
  have hK : IsCompact K := (isCompact_closedBall x (ρ / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) inter_subset_right
  have hKS : K ⊆ S' := fun z hz => ⟨closedBall_subset_ball (half_lt_self hρ) hz.2, hz.1⟩
  have hj := exists_uniform_adapted_halfPlane_jets (Ω := Ω')
    (fun z hz => by
      have hxconj : starRingEnd ℂ x = x := Complex.conj_eq_iff_im.2 hx₀
      have hd : dist (starRingEnd ℂ z) x = dist z x := by
        simpa only [hxconj] using Complex.dist_conj_conj z x
      exact mem_ball.2 (hd.trans_lt (mem_ball.1 hz)))
    hU (isCompact_closedBall _ _) hcU (fun n => hAs (n + N₁)) hAs₀
    (fun k y hy => shift_convergence (hAc k y hy) N₁) hgsm hgm hcrg
    (fun n z hz w => by
      have ht := (θ (n + N₁)).map_source (hsrc n hz)
      have h := ContMDiffAlmostComplexStructure.chartPushforward_apply_chartPushforward_apply
        ((J ((n + N₁) + N₀)).toContMDiff ⊤)
        (θ (n + N₁)).toOpenPartialHomeomorph ht
        ((θ (n + N₁)).mdifferentiableAt (by simp) ((θ (n + N₁)).symm.map_source ht))
        ((θ (n + N₁)).symm.mdifferentiableAt (by simp) ht) w
      simpa only [A, g, Function.comp_apply,
        SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using h)
    (fun n s hs => by
      have hz : (s : ℂ) ∈ S' := ⟨hs, by change 0 ≤ (s : ℂ).im; simp⟩
      exact ((hθ (n + N₁)).1.isImage.apply_mem_iff (hsrc n hz)).2
        (huL _ s (hsub hz).2 (by simp)))
    (fun n s hs w => by
      have hz : (s : ℂ) ∈ S' := ⟨hs, by change 0 ≤ (s : ℂ).im; simp⟩
      have hzero := ((hθ (n + N₁)).1.isImage.apply_mem_iff (hsrc n hz)).2
        (huL _ s (hsub hz).2 (by simp))
      have h := (hθ (n + N₁)).1.chartPushforward_of_snd_eq_zero _
        ((θ (n + N₁)).map_source (hsrc n hz)) hzero
      rw [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] at h
      exact DFunLike.congr_fun h w)
    (fun Q hQS _ => ⟨Dq * |C|, fun n z hz => hggrad n z (hQS hz)⟩) hK hKS
  have hcj := exists_uniform_canonical_jets_of_adapted_jets (i a)
    (fun n => θ (n + N₁)) ψ₀ hU (isCompact_closedBall _ _) hcU
    (fun n => inter_subset_left.trans (hθ (n + N₁)).2.2.2.2.1)
    (inter_subset_left.trans hT₀)
    (fun n y hy => (hθ (n + N₁)).2.2.1
      ((θ (n + N₁)).symm.map_source ((hθ (n + N₁)).2.2.2.2.1 hy.1)))
    (fun y hy => hsrc₀ (ψ₀.symm.map_source (hT₀ hy.1)))
    (fun k y hy => shift_convergence (has k y hy.1) N₁)
    hS' hKS (fun n => (hu _).mono hsub) hsrc hgm hj
  refine ⟨ρ / 2, half_pos hρ, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hcj k
  refine ⟨B, (eventually_ge_atTop (N₀ + N₁)).mono fun n hn z hz => ?_⟩
  have hindex : ((n - (N₀ + N₁)) + N₁) + N₀ = n := by omega
  have hb := hB (n - (N₀ + N₁)) z hz
  change ‖iteratedFDerivWithin ℝ k (χ ∘ v ((n - (N₀ + N₁)) + N₁))
    (ball x ρ ∩ HP) z‖ ≤ B at hb
  rw [inter_comm, iteratedFDerivWithin_inter_open isOpen_ball (hKS hz).1] at hb
  simpa only [χ, v, hindex] using hb

end JainFirst.HigherConvergence
