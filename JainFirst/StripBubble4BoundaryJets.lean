module

public import JainFirst.StripBubble4Coordinates
public import JainFirst.StripBubble4ChartFields
public import JainFirst.HigherJetChartChanges
public import JainFirst.StableExtraction3BoundaryRegularity
import all JainFirst.HigherJetCoordinateTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Analysis.Normed.Lp.WithLp
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Source-dependent manifold jets at a Lagrangian boundary

A single chart adapted to the limiting boundary structure suffices when all
source fields equal that structure on the real trace. Joint coefficient
convergence controls the interior of the half-plane window. No collar equality
is used.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

set_option backward.isDefEq.respectTransparency false

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem chart_cauchyRiemannWithinAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (J : SmoothAlmostComplexStructure I M) {u : ℂ → M} {S : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z)
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S z) (hm : u z ∈ ψ.source)
    (hCR : mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    fderivWithin ℝ (ψ ∘ u) S z Complex.I =
      J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
        (fderivWithin ℝ (ψ ∘ u) S z 1) := by
  have hdψ := ψ.mdifferentiableAt (by simp) hm
  have hdψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hm)
  have hchain := mfderivWithin_comp (u := univ) z hdψ.mdifferentiableWithinAt
    hu (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hchain
  have hd (v : ℂ) : fderivWithin ℝ (ψ ∘ u) S z v =
      mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z v) :=
    DFunLike.congr_fun hchain (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  have hJ := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism
    ψ.toOpenPartialHomeomorph hm hdψ hdψs
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJ
  rw [hd Complex.I, hd 1, hCR]
  exact congrArg
    (fun L : TangentSpace I (u z) →L[ℝ] TangentSpace 𝓘(ℝ, V) (ψ (u z)) ↦
      (L (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ)) : V)) hJ

/-- Equality with the limiting structure on the real boundary, joint smooth
coefficient convergence, and compact embedded gradient bounds give all canonical
jets on one closed half-plane window. The window is independent of the order. -/
theorem exists_local_domain_halfPlane_jets_of_embedded_gradient
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → ℂ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0)
    (a : N) (p : M) (hp : i a ∈ (extChartAt I p).source) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (boundaryHalfPlane ∩ Ω))
    (hCR : ∀ n, ∀ z ∈ boundaryHalfPlane ∩ Ω,
      mfderivWithin 𝓘(ℝ, ℂ) I (u n) boundaryHalfPlane z Complex.I =
        J n z (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ n, ∀ z ∈ Ω, z.im = 0 → u n z ∈ range i)
    (hfixed : ∀ n, ∀ z ∈ Ω, z.im = 0 → J n z = J₀)
    (hA : ∀ n, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target))
    {Jlim : ℂ → SmoothAlmostComplexStructure I M}
    (hAlim : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (Jlim q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target))
    (hconv : ∀ k : ℕ, ∀ q ∈ univ ×ˢ (extChartAt I p).target,
      TendstoContDiffAt ℝ k (fun n (q : ℂ × E) ↦ (J n q.1).inChart p q.2)
        (fun q : ℂ × E ↦ (Jlim q.1).inChart p q.2) atTop q)
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C)
    (hlim : Tendsto (fun q : ℕ × ℂ ↦ e (u q.1 q.2))
      (atTop ×ˢ 𝓝[boundaryHalfPlane ∩ Ω] x) (𝓝 (e (i a)))) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ boundaryHalfPlane ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) boundaryHalfPlane z‖ ≤ B := by
  obtain ⟨ψ, haψ, -, himage, -, hstd⟩ := exists_lagrangianBoundaryChart hω hJ₀ hL a
  let V := BoundaryCoordinates (Module.finrank ℝ F)
  let χ := extChartAt I p
  let T := (smoothChartTransition p ψ).source
  have hT : IsOpen T := (smoothChartTransition p ψ).open_source
  have hTdef : T = ψ.target ∩ ψ.symm ⁻¹' χ.source := by
    dsimp only [T]
    rw [smoothChartTransition, PartialDiffeomorph.trans_source, extended_source]
    rfl
  have haT : ψ (i a) ∈ T := by
    rw [hTdef]
    refine ⟨ψ.map_source haψ, ?_⟩
    change ψ.symm (ψ (i a)) ∈ χ.source
    rw [PartialDiffeomorph.symm_toPartialEquiv, ψ.toPartialEquiv.left_inv haψ]
    exact hp
  have hTψ : T ⊆ ψ.target := by rw [hTdef]; exact inter_subset_left
  have hTχ : MapsTo ψ.symm T χ.source := by rw [hTdef]; exact fun _ hz ↦ hz.2
  let A (n : ℕ) (q : ℂ × V) := (J n q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2
  let A₀ (q : ℂ × V) := (Jlim q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2
  have hAs (n : ℕ) : ContDiffOn ℝ ∞ (A n) (univ ×ˢ T) :=
    contDiffOn_domain_chartPushforward p ψ (hA n)
  have hAs₀ : ContDiffOn ℝ ∞ A₀ (univ ×ˢ T) :=
    contDiffOn_domain_chartPushforward p ψ hAlim
  have hAc (k : ℕ) (q : ℂ × V) (hq : q ∈ univ ×ˢ T) :
      TendstoContDiffAt ℝ k A A₀ atTop q :=
    tendstoContDiffAt_domain_chartPushforward p ψ hA hAlim hconv k q hq.2
  obtain ⟨V₀, hV₀, haV₀, r, hr, hre⟩ :=
    (he'.isImmersionAt (i a)).exists_contMDiffOn_retraction he
  let Q := V₀ ∩ r ⁻¹' ψ.source
  have hQ : IsOpen Q := hr.continuousOn.isOpen_inter_preimage hV₀ ψ.open_source
  have haQ : e (i a) ∈ Q := ⟨haV₀, by rwa [mem_preimage, hre _ haV₀]⟩
  let q := ψ ∘ r
  have hq : ContDiffOn ℝ ∞ q Q := contMDiffOn_iff_contDiffOn.1
    (ψ.contMDiffOn.comp (hr.mono inter_subset_left) (fun _ hz ↦ hz.2))
  let g (n : ℕ) := ψ ∘ u n
  have hQmem := hlim.eventually (hQ.mem_nhds haQ)
  have hgval : Tendsto (fun b : ℕ × ℂ ↦ g b.1 b.2)
      (atTop ×ˢ 𝓝[boundaryHalfPlane ∩ Ω] x) (𝓝 (ψ (i a))) := by
    have h := (hq.contDiffAt (hQ.mem_nhds haQ)).continuousAt.tendsto.comp hlim
    rw [show q (e (i a)) = ψ (i a) from congrArg ψ (hre _ haV₀)] at h
    exact h.congr' (hQmem.mono fun b hb ↦ congrArg ψ (hre _ hb.1))
  obtain ⟨t, ht, htT⟩ := Metric.isOpen_iff.1 hT _ haT
  let c := t / 2
  have hc : 0 < c := half_pos ht
  have hcT : closedBall (ψ (i a)) c ⊆ T :=
    (closedBall_subset_ball (half_lt_self ht)).trans htT
  let Dq := ‖fderiv ℝ q (e (i a))‖ + 1
  have hqD := ((hq.contDiffAt (hQ.mem_nhds haQ)).continuousAt_fderiv (by simp)).tendsto
    |>.comp hlim
  have hnear : ∀ᶠ b : ℕ × ℂ in atTop ×ˢ 𝓝[boundaryHalfPlane ∩ Ω] x,
      e (u b.1 b.2) ∈ Q ∧ g b.1 b.2 ∈ ball (ψ (i a)) c ∧
        ‖fderiv ℝ q (e (u b.1 b.2))‖ ≤ Dq := by
    filter_upwards [hQmem, hgval.eventually (ball_mem_nhds _ hc),
      hqD.norm.eventually (gt_mem_nhds (lt_add_one _))] with b hb hg hd
    exact ⟨hb, hg, hd.le⟩
  obtain ⟨P, hP, X, hX, hlocal⟩ := eventually_prod_iff.1 hnear
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hP
  obtain ⟨r₀, hr₀, hrX⟩ := Metric.mem_nhdsWithin_iff.1 hX
  obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  let ρ := min r₀ s / 2
  have hρ : 0 < ρ := half_pos (lt_min hr₀ hs)
  let O : Opens ℂ := ⟨ball x ρ, isOpen_ball⟩
  let S := (O : Set ℂ) ∩ boundaryHalfPlane
  have hS : UniqueDiffOn ℝ S := by
    rw [show S = boundaryHalfPlane ∩ (O : Set ℂ) from inter_comm _ _]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter O.isOpen
  have hsub : S ⊆ boundaryHalfPlane ∩ Ω := fun z hz ↦ ⟨hz.2,
    hsΩ (ball_subset_ball ((half_le_self (lt_min hr₀ hs).le).trans
      (min_le_right _ _)) hz.1)⟩
  have hl (n : ℕ) (z : ℂ) (hz : z ∈ S) := hlocal
    (hN₀ _ (Nat.le_add_left N₀ n))
    (hrX ⟨ball_subset_ball ((half_le_self (lt_min hr₀ hs).le).trans
      (min_le_left _ _)) hz.1, hsub hz⟩)
  have hsrc (n : ℕ) : MapsTo (u (n + N₀)) S ψ.source := by
    intro z hz
    have h := (hl n z hz).1.2
    rwa [mem_preimage, hre _ (hl n z hz).1.1] at h
  have hgm (n : ℕ) : MapsTo (g (n + N₀)) S (closedBall (ψ (i a)) c) :=
    fun z hz ↦ ball_subset_closedBall (hl n z hz).2.1
  have hgsm (n : ℕ) : ContDiffOn ℝ ∞ (g (n + N₀)) S := contMDiffOn_iff_contDiffOn.1
    (ψ.contMDiffOn.comp ((hu _).mono hsub) (hsrc n))
  have hbig : IsCompact (boundaryHalfPlane ∩ closedBall x ρ) :=
    (isCompact_closedBall x ρ).of_isClosed_subset
      ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) inter_subset_right
  have hbigΩ : boundaryHalfPlane ∩ closedBall x ρ ⊆ boundaryHalfPlane ∩ Ω :=
    fun z hz ↦ ⟨hz.1, hsΩ (closedBall_subset_ball
      ((half_lt_self (lt_min hr₀ hs)).trans_le (min_le_right _ _)) hz.2)⟩
  obtain ⟨C, hC⟩ := hbd _ hbig hbigΩ
  have hgD (n : ℕ) (z : ℂ) (hz : z ∈ S) :
      ‖fderivWithin ℝ (g (n + N₀)) S z‖ ≤ Dq * |C| := by
    have heq : EqOn (g (n + N₀)) (q ∘ (e ∘ u (n + N₀))) S :=
      fun y hy ↦ (congrArg ψ (hre _ (hl n y hy).1.1)).symm
    have hdq := (hq.contDiffAt (hQ.mem_nhds (hl n z hz).1)).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    rw [fderivWithin_congr' heq hz, fderivWithin_comp z
      hdq.differentiableWithinAt
      ((contMDiffOn_iff_contDiffOn.1
        (he'.contMDiff.comp_contMDiffOn ((hu _).mono hsub))).differentiableOn
          (by simp) z hz) (mapsTo_univ _ _) (hS z hz), fderivWithin_univ]
    apply (opNorm_comp_le _ _).trans
    apply mul_le_mul (hl n z hz).2.2 _ (norm_nonneg _) (by dsimp [Dq]; positivity)
    rw [show S = boundaryHalfPlane ∩ (O : Set ℂ) from inter_comm _ _,
      fderivWithin_inter (O.isOpen.mem_nhds hz.1)]
    exact (hC _ z ⟨hz.2, ball_subset_closedBall hz.1⟩).trans (le_abs_self _)
  have hcrg (n : ℕ) (z : ℂ) (hz : z ∈ S) :=
    chart_cauchyRiemannWithinAt ψ (J (n + N₀) z) (hS z hz)
      (((hu _).mono hsub).mdifferentiableOn (by simp) z hz) (hsrc n hz)
      (by
        rw [show S = boundaryHalfPlane ∩ (O : Set ℂ) from inter_comm _ _,
          mfderivWithin_inter (O.isOpen.mem_nhds hz.1)]
        exact hCR _ z (hsub hz))
  let K := boundaryHalfPlane ∩ closedBall x (ρ / 2)
  have hK : IsCompact K := (isCompact_closedBall x (ρ / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) inter_subset_right
  have hKS : K ⊆ S := fun z hz ↦ ⟨closedBall_subset_ball (half_lt_self hρ) hz.2, hz.1⟩
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ _) (LinearIsometryEquiv.neg ℝ)
  have hRv (v : V) : (R v).ofLp = (v.ofLp.1, -v.ofLp.2) := rfl
  have hfixedg (n : ℕ) (s : ℝ) (hs : (s : ℂ) ∈ O) :
      A (n + N₀) (s, g (n + N₀) s) = boundaryStandardComplex (Module.finrank ℝ F) := by
    have hz : (s : ℂ) ∈ S := ⟨hs, by simp [boundaryHalfPlane]⟩
    dsimp only [A]
    rw [hfixed _ s (hsub hz).2 (by simp)]
    exact hstd _ ⟨ψ.map_source (hsrc n hz),
      (himage.apply_mem_iff (hsrc n hz)).2 (huL _ s (hsub hz).2 (by simp))⟩
  have hshift : StrictMono (fun n : ℕ ↦ n + N₀) :=
    fun _ _ h ↦ Nat.add_lt_add_right h _
  have hj := exists_uniform_halfPlane_jets_of_domain_data (R := R)
    (fun v ↦ (WithLp.ext_iff 2).2 (by rw [hRv, hRv]; simp only [neg_neg]))
    (fun z hz ↦ by
      have hxconj : starRingEnd ℂ x = x := Complex.conj_eq_iff_im.2 hx₀
      have hd : dist (starRingEnd ℂ z) x = dist z x := by
        simpa only [hxconj] using Complex.dist_conj_conj z x
      exact mem_ball.2 (hd.trans_lt (mem_ball.1 hz)))
    (by rw [show closure (O : Set ℂ) = closedBall x ρ from closure_ball _ hρ.ne']
        exact isCompact_closedBall _ _)
    hT (isCompact_closedBall _ _) hcT (fun n ↦ hAs (n + N₀)) hAs₀
    (fun k q hq ↦ tendstoContDiffAt_iff.2 fun j hj ↦
      ((hAc k q hq).tendsto_iteratedFDeriv hj).comp
        (hshift.tendsto_atTop.prodMap tendsto_id))
    (fun n ↦ (hgsm n).of_le (by simp)) hgm hcrg
    (fun n z hz v ↦ by
      simpa only [A, g, Function.comp_apply,
        SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
        (J (n + N₀) z).toContMDiff ⊤ |>.chartPushforward_apply_chartPushforward_apply
          ψ.toOpenPartialHomeomorph (ψ.map_source (hsrc n hz))
          (ψ.mdifferentiableAt (by simp) (ψ.map_target (ψ.map_source (hsrc n hz))))
          (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hsrc n hz))) v)
    (fun n s hs ↦ by
      have hz : (s : ℂ) ∈ S := ⟨hs, by simp [boundaryHalfPlane]⟩
      have hb := (himage.apply_mem_iff (hsrc n hz)).2 (huL _ s (hsub hz).2 (by simp))
      change g (n + N₀) s ∈ boundaryPlane (Module.finrank ℝ F) at hb
      have hb' := mem_boundaryPlane.1 hb
      exact (WithLp.ext_iff 2).2 (Prod.ext rfl (by simpa only [hRv] using
        (show -(g (n + N₀) s).ofLp.2 = (g (n + N₀) s).ofLp.2 by rw [hb']; simp))))
    (fun n s hs v ↦ by
      rw [hfixedg n s hs]
      exact (WithLp.ext_iff 2).2 (by
        change (R (boundaryStandardComplex (Module.finrank ℝ F) v)).ofLp =
          (-boundaryStandardComplex (Module.finrank ℝ F) (R v)).ofLp
        simp only [hRv, WithLp.ofLp_neg, boundaryStandardComplex_ofLp, neg_neg]
        rfl))
    (fun Q hQS _ ↦ ⟨Dq * |C|, fun n z hz ↦ hgD n z (hQS hz)⟩) hK hKS
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have houter : ContDiffOn ℝ ∞ (χ ∘ ψ.symm) T := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (ψ.symm.contMDiffOn.mono hTψ) hTχ)
  have hcj := exists_uniform_within_jet_bounds_comp hS hT.uniqueDiffOn hKS hgsm
    (fun _ ↦ houter) (fun n ↦ (hgm n).mono_right hcT) hj (fun k ↦ by
      have hob := (houter.of_le (m := k) (by simp))
      obtain ⟨B, -, hB⟩ := hob.exists_nonneg_bound_iteratedFDeriv_of_isOpen
        hT (isCompact_closedBall _ _) hcT
      exact ⟨B, fun n j hj z hz ↦ by
        rw [iteratedFDerivWithin_of_isOpen j hT (hcT (hgm n (hKS hz)))]
        exact hB j hj _ (hgm n (hKS hz))⟩)
  refine ⟨ρ / 2, half_pos hρ, fun k ↦ ?_⟩
  obtain ⟨B, hB⟩ := hcj k
  refine ⟨B, (eventually_ge_atTop N₀).mono fun n hn z hz ↦ ?_⟩
  have heq : EqOn ((χ ∘ ψ.symm) ∘ g n) (χ ∘ u n) S := fun y hy ↦ by
    simpa only [g, Function.comp_apply, Nat.sub_add_cancel hn,
      PartialDiffeomorph.symm_toPartialEquiv] using
      congrArg χ (ψ.left_inv (hsrc (n - N₀) hy))
  have hb := hB (n - N₀) z hz
  rw [Nat.sub_add_cancel hn] at hb
  rw [iteratedFDerivWithin_congr heq (hKS hz),
    show S = boundaryHalfPlane ∩ (O : Set ℂ) from inter_comm _ _,
    iteratedFDerivWithin_inter_open O.isOpen (hKS hz).1] at hb
  exact hb

end JainFirst.HigherConvergence
