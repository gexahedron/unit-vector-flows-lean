module

public import JainFirst.StripBubble3DomainJets
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Domain-dependent manifold jets from embedded gradient bounds

A fixed smooth retraction transfers the initial derivative bound to any prescribed
canonical chart containing the limit value. Local coordinate coefficients converge
in every order, so the localized interior estimate supplies all canonical jets on
one fixed source ball.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem extChart_cauchyRiemann {u : ℂ → M} {S : Set ℂ} {x : ℂ} {y : M}
    (hS : UniqueDiffWithinAt ℝ S x) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S x)
    (hx : u x ∈ (extChartAt I y).source) (J : SmoothAlmostComplexStructure I M)
    (hCR : mfderivWithin 𝓘(ℝ, ℂ) I u S x Complex.I =
      J (u x) (mfderivWithin 𝓘(ℝ, ℂ) I u S x (1 : ℂ))) :
    fderivWithin ℝ (extChartAt I y ∘ u) S x Complex.I =
      J.inChart y (extChartAt I y (u x)) (fderivWithin ℝ (extChartAt I y ∘ u) S x 1) := by
  let χ := extChartAt I y
  have hdχ := mdifferentiableAt_extChartAt (I := I) (x := y)
    (by simpa only [extChartAt_source I] using hx)
  have hcomp := mfderivWithin_comp (u := univ) x hdχ.mdifferentiableWithinAt hu
    (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hcomp
  let d : ℂ →L[ℝ] TangentSpace I (u x) := mfderivWithin 𝓘(ℝ, ℂ) I u S x
  let dχ := mfderiv I 𝓘(ℝ, E) χ (u x)
  have hc (q : ℂ) : fderivWithin ℝ (χ ∘ u) S x q = dχ (d q) :=
    DFunLike.congr_fun hcomp (show TangentSpace 𝓘(ℝ, ℂ) x from q)
  have hi : mfderivWithin 𝓘(ℝ, E) I χ.symm (range I) (χ (u x)) (dχ (d 1)) = d 1 :=
    DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx) (d 1)
  have h := J.inChart_extChartAt_apply_eq_mfderiv y hx (dχ (d 1))
  change J.inChart y (χ (u x)) (dχ (d 1)) =
    dχ (J (u x) (mfderivWithin 𝓘(ℝ, E) I χ.symm (range I) (χ (u x)) (dχ (d 1)))) at h
  change fderivWithin ℝ (χ ∘ u) S x Complex.I = J.inChart y (χ (u x))
    (fderivWithin ℝ (χ ∘ u) S x 1)
  rw [hc Complex.I, hc 1, h, hi]
  exact congrArg dχ hCR

/-- Uniform local embedded first derivatives and convergence of values give all
canonical chart jets near an interior point. The chosen canonical chart can be any
one containing the limit value, and the source ball is independent of the order. -/
theorem exists_local_domain_jets_of_embedded_gradient
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {J : ℕ → ℂ → SmoothAlmostComplexStructure I M}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) Ω)
    (hCR : ∀ n, ∀ z ∈ Ω, mfderiv 𝓘(ℝ, ℂ) I (u n) z Complex.I =
      J n z (u n z) (mfderiv 𝓘(ℝ, ℂ) I (u n) z (1 : ℂ)))
    (p m : M) (hmp : m ∈ (extChartAt I p).source)
    {A₀ : ℂ × E → E →L[ℝ] E}
    (hA : ∀ n, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target))
    (hA₀ : ContDiffOn ℝ ∞ A₀ (univ ×ˢ (extChartAt I p).target))
    (hconv : ∀ k : ℕ, ∀ q ∈ univ ×ˢ (extChartAt I p).target,
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart p a.2)
        A₀ atTop q)
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderiv ℝ (e ∘ u n) z‖ ≤ C)
    (hlim : Tendsto (fun q : ℕ × ℂ => e (u q.1 q.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (e m))) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ closedBall x r,
      ‖iteratedFDeriv ℝ k (extChartAt I p ∘ u n) z‖ ≤ B := by
  let χ := extChartAt I p
  obtain ⟨V, hV, hmV, r, hr, hre⟩ :=
    (he'.isImmersionAt m).exists_contMDiffOn_retraction he
  let Q := V ∩ r ⁻¹' χ.source
  have hQ : IsOpen Q := hr.continuousOn.isOpen_inter_preimage hV (isOpen_extChartAt_source p)
  have hmQ : e m ∈ Q := ⟨hmV, by
    change r (e m) ∈ χ.source
    rwa [hre m hmV]⟩
  let q := χ ∘ r
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hq : ContDiffOn ℝ ∞ q Q := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (hr.mono inter_subset_left) (fun _ hz => hz.2))
  let f (n : ℕ) := e ∘ u n
  let g (n : ℕ) := χ ∘ u n
  have hQmem := hlim.eventually (hQ.mem_nhds hmQ)
  have hgval : Tendsto (fun a : ℕ × ℂ => g a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 (χ m)) := by
    have h := (hq.contDiffAt (hQ.mem_nhds hmQ)).continuousAt.tendsto.comp hlim
    rw [show q (e m) = χ m from congrArg χ (hre m hmV)] at h
    refine h.congr' ?_
    filter_upwards [hQmem] with a ha
    exact congrArg χ (hre (u a.1 a.2) ha.1)
  obtain ⟨t, ht, htχ⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target p) (χ m)
    (χ.map_source hmp)
  let c := t / 2
  have hc : 0 < c := half_pos ht
  have hcχ : closedBall (χ m) c ⊆ χ.target := (closedBall_subset_ball (half_lt_self ht)).trans htχ
  let Cq := ‖fderiv ℝ q (e m)‖ + 1
  have hqD := ((hq.contDiffAt (hQ.mem_nhds hmQ)).continuousAt_fderiv (by simp)).tendsto
    |>.comp hlim
  have hnear : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝 x,
      e (u a.1 a.2) ∈ Q ∧ g a.1 a.2 ∈ ball (χ m) c ∧
        ‖fderiv ℝ q (e (u a.1 a.2))‖ ≤ Cq := by
    filter_upwards [hQmem, hgval.eventually (ball_mem_nhds _ hc),
      hqD.norm.eventually (gt_mem_nhds (lt_add_one _))] with a ha hb hc
    exact ⟨ha, hb, hc.le⟩
  obtain ⟨P, hP, X, hX, hlocal⟩ := eventually_prod_iff.1 hnear
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  obtain ⟨ρ, hρ, hρX⟩ := Metric.mem_nhds_iff.1 (hX.and (hΩ.mem_nhds hx))
  let Ω' : Opens ℂ := ⟨ball x (ρ / 2), isOpen_ball⟩
  have hΩ'Ω : (Ω' : Set ℂ) ⊆ Ω := fun z hz =>
    (hρX (ball_subset_ball (half_le_self hρ.le) hz)).2
  have hl (n : ℕ) (z : ℂ) (hz : z ∈ Ω') := hlocal
    (hN (n + N) (Nat.le_add_left _ _))
    (hρX (ball_subset_ball (half_le_self hρ.le) hz)).1
  have hχmem (n : ℕ) (z : ℂ) (hz : z ∈ Ω') : u (n + N) z ∈ χ.source := by
    have h := (hl n z hz).1.2
    change r (e (u (n + N) z)) ∈ χ.source at h
    rwa [hre _ (hl n z hz).1.1] at h
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g (n + N)) Ω' :=
    contMDiffOn_iff_contDiffOn.1 (hχ.comp ((hu _).mono hΩ'Ω) (hχmem n))
  have hKΩ : closedBall x (ρ / 2) ⊆ Ω := fun z hz =>
    (hρX (closedBall_subset_ball (half_lt_self hρ) hz)).2
  obtain ⟨D, hD⟩ := hbd _ (isCompact_closedBall x (ρ / 2)) hKΩ
  have hgD (n : ℕ) (z : ℂ) (hz : z ∈ Ω') : ‖fderiv ℝ (g (n + N)) z‖ ≤ Cq * |D| := by
    have hf : ContDiffOn ℝ ∞ (f (n + N)) Ω := contMDiffOn_iff_contDiffOn.1
      (he'.contMDiff.comp_contMDiffOn (hu _))
    have heq : q ∘ f (n + N) =ᶠ[𝓝 z] g (n + N) := by
      filter_upwards [Ω'.isOpen.mem_nhds hz] with w hw
      exact congrArg χ (hre _ (hl n w hw).1.1)
    rw [← heq.fderiv_eq, fderiv_comp z
      ((hq.contDiffAt (hQ.mem_nhds (hl n z hz).1)).differentiableAt (by simp))
      ((hf.contDiffAt (hΩ.mem_nhds (hΩ'Ω hz))).differentiableAt (by simp))]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hl n z hz).2.2
      ((hD _ z (ball_subset_closedBall hz)).trans (le_abs_self _)) (norm_nonneg _)
      (by dsimp [Cq]; positivity))
  have hAc (k : ℕ) (y : ℂ × E) (hy : y ∈ univ ×ˢ χ.target) :
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J (n + N) a.1).inChart p a.2)
        A₀ atTop y := by
    have hs : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ h ↦ Nat.add_lt_add_right h _
    exact tendstoContDiffAt_iff.2 fun i hi ↦
      ((hconv k y hy).tendsto_iteratedFDeriv hi).comp (hs.tendsto_atTop.prodMap tendsto_id)
  have hcrg (n : ℕ) (z : ℂ) (hz : z ∈ Ω') :
      fderiv ℝ (g (n + N)) z Complex.I = (J (n + N) z).inChart p (g (n + N) z)
        (fderiv ℝ (g (n + N)) z 1) := by
    have h := extChart_cauchyRiemann (Ω'.isOpen.uniqueDiffOn z hz)
      (((hu _).mono hΩ'Ω).mdifferentiableOn (by simp) z hz) (hχmem n z hz) (J (n + N) z)
      (by
        rw [mfderivWithin_of_mem_nhds (Ω'.isOpen.mem_nhds hz)]
        exact hCR _ z (hΩ'Ω hz))
    simpa only [g, χ, Function.comp_apply,
      fderivWithin_of_mem_nhds (Ω'.isOpen.mem_nhds hz)] using h
  let K := closedBall x (ρ / 4)
  have hKΩ' : K ⊆ (Ω' : Set ℂ) := closedBall_subset_ball (by linarith)
  have hj := exists_uniform_interior_jets_of_domain_data (Ω := Ω')
    (by
      change IsCompact (closure (ball x (ρ / 2)))
      rw [closure_ball _ (half_pos hρ).ne']
      exact isCompact_closedBall x (ρ / 2))
    (isOpen_extChartAt_target p) (isCompact_closedBall _ _) hcχ
    (fun n => hA (n + N)) hA₀ hAc hg
    (fun n z hz => ball_subset_closedBall (hl n z hz).2.1) hcrg
    (fun n z hz w => (J (n + N) z).inChart_inChart p (χ.map_source (hχmem n z hz)) w)
    (fun Q hQΩ _ => ⟨Cq * |D|, fun n z hz => hgD n z (hQΩ hz)⟩)
    (isCompact_closedBall _ _) hKΩ'
  refine ⟨ρ / 4, by positivity, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hj k
  refine ⟨B, (eventually_ge_atTop N).mono fun n hn z hz => ?_⟩
  simpa only [g, Nat.sub_add_cancel hn] using hB (n - N) z hz

end JainFirst.HigherConvergence
