module

public import JainFirst.UniformEllipticCoordinates
public import JainFirst.HigherConvergenceModel
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Boundary derivative equicontinuity in a smooth embedding

Converging adapted charts and a local retraction supply all moving-coordinate hypotheses.
Only locally uniform convergence of values and bounds for the first derivatives of the
embedded maps are required from the sequence. Finite prefixes are restored by continuity.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

private theorem shift_convergence {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {f : ℕ → E → V} {f₀ : E → V}
    {x : E} (h : TendstoContDiffAt ℝ k f f₀ atTop x) (N : ℕ) :
    TendstoContDiffAt ℝ k (fun n ↦ f (n + N)) f₀ atTop x := by
  have hs : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ h ↦ Nat.add_lt_add_right h N
  exact tendstoContDiffAt_iff.2 fun j hj ↦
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
private theorem mem_chartTransition_source (p : M)
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, F × F) M (F × F) 3)
    (hψ : ψ.source ⊆ (extChartAt Iₘ p).source) {y : F × F} (hy : y ∈ ψ.target) :
    y ∈ (chartTransition p ψ).source := by
  change y ∈ (ψ.symm.trans (extChartPartialDiffeomorph Iₘ 3 p)).source
  rw [PartialDiffeomorph.trans_source]
  refine ⟨hy, ?_⟩
  rw [extChartPartialDiffeomorph_source, (isOpen_extChartAt_target p).interior_eq]
  exact ⟨hψ (ψ.symm.map_source hy),
    (extChartAt Iₘ p).map_source (hψ (ψ.symm.map_source hy))⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Iₘ.Boundaryless] in
private theorem transition_apply (p : M)
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, F × F) M (F × F) 3) :
    ⇑(chartTransition p ψ) = extChartAt Iₘ p ∘ ψ.symm := by
  rw [chartTransition, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Iₘ.Boundaryless] in
private theorem transition_symm_apply (p : M)
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, F × F) M (F × F) 3) :
    ⇑(chartTransition p ψ).symm = ψ ∘ (extChartAt Iₘ p).symm := by
  rw [chartTransition, PartialDiffeomorph.coe_trans_symm]
  funext z
  exact congrArg ψ (extChartPartialDiffeomorph_symm_apply Iₘ 3 p z)

/-- Boundary derivative equicontinuity for varying manifold-valued half-plane curves.
The first derivatives are measured in the fixed embedding. Adapted charts, their
coordinate maps, and both joint differential limits are constructed in the proof. -/
theorem equicontinuousWithinAt_embedded_fderivWithin_of_boundary_halfPlane
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0) (a : N)
    {u : ℕ → ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) (boundaryHalfPlane ∩ Ω))
    (hCR : ∀ n, ∀ z ∈ boundaryHalfPlane ∩ Ω,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ n, ∀ z ∈ Ω, z.im = 0 → u n z ∈ range i)
    (hconv : ∀ y ∈ (extChartAt Iₘ (i a)).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart (i a)) (J₀.inChart (i a)) atTop y)
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C)
    (hlim : Tendsto (fun p : ℕ × ℂ ↦ e (u p.1 p.2))
      (atTop ×ˢ 𝓝[boundaryHalfPlane ∩ Ω] x) (𝓝 (e (i a)))) :
    EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (e ∘ u n) boundaryHalfPlane)
      (boundaryHalfPlane ∩ Ω) x := by
  let HP := boundaryHalfPlane
  let D := HP ∩ Ω
  have hxD : x ∈ D := ⟨hx₀.ge, hx⟩
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_setOfPred_le_im 0).inter hΩ
  have hF (n : ℕ) : ContDiffOn ℝ 2 (e ∘ u n) D := contMDiffOn_iff_contDiffOn.mp
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num)))
  have hFc (n : ℕ) : ContinuousWithinAt
      (fderivWithin ℝ (e ∘ u n) HP) D x := by
    have heq : EqOn (fderivWithin ℝ (e ∘ u n) HP)
        (fderivWithin ℝ (e ∘ u n) D) D := fun z hz ↦ by
      change fderivWithin ℝ (e ∘ u n) HP z =
        fderivWithin ℝ (e ∘ u n) (HP ∩ Ω) z
      exact (fderivWithin_inter (hΩ.mem_nhds hz.2)).symm
    exact (((hF n).continuousOn_fderivWithin hD (by norm_num)).congr heq) x hxD
  obtain ⟨ψ₀, ψ, S, T, had₀, hpψ₀, hsrc₀, hS, hpS, hSχ, hSm₀,
    hT, hpT, hT₀, hψ, ha, hb⟩ := exists_converging_adaptedCharts hL hJ₀ a hconv
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hψ
  let θ (n : ℕ) := ψ (n + N₀)
  let v (n : ℕ) := u (n + N₀)
  let A (n : ℕ) := (J (n + N₀)).chartPushforward (θ n).toOpenPartialHomeomorph
  let A₀ := J₀.chartPushforward ψ₀.toOpenPartialHomeomorph
  have hθ (n : ℕ) := hN₀ (n + N₀) (Nat.le_add_left _ _)
  have has (y : F × F) (hy : y ∈ T) : TendstoContDiffAt ℝ 3
      (fun n ↦ extChartAt Iₘ (i a) ∘ (θ n).symm)
      (extChartAt Iₘ (i a) ∘ ψ₀.symm) atTop y := shift_convergence (ha y hy) N₀
  have hbs (y : E) (hy : y ∈ S) : TendstoContDiffAt ℝ 3
      (fun n ↦ θ n ∘ (extChartAt Iₘ (i a)).symm)
      (ψ₀ ∘ (extChartAt Iₘ (i a)).symm) atTop y := shift_convergence (hb y hy) N₀
  obtain ⟨Q, q, q₀, hQ, hpQ, hq, hq₀, hbsm, hqc, hqcp, hqconv, hbconv⟩ :=
    exists_retraction_coordinates he he' (i a) ψ₀ θ hS hpS hSχ
      (fun n ↦ (hθ n).2.2.2.2.2) hSm₀ (fun n ↦ (hθ n).2.2.1) hsrc₀
      hT hpT (fun n ↦ (hθ n).2.2.2.2.1) hT₀ has hbs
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
  have hAconv : TendstoContDiffAt ℝ 2 A A₀ atTop (ψ₀ (i a)) := by
    have hcenter : chartTransition (i a) ψ₀ (ψ₀ (i a)) = extChartAt Iₘ (i a) (i a) := by
      rw [transition_apply]
      change extChartAt Iₘ (i a) (ψ₀.symm (ψ₀ (i a))) = extChartAt Iₘ (i a) (i a)
      exact congrArg (extChartAt Iₘ (i a)) (ψ₀.left_inv hpψ₀)
    apply tendstoContDiffAt_chartPushforward
      (mem_chartTransition_source (i a) ψ₀ hsrc₀ (hT₀ hpT))
      (by
        filter_upwards [tendsto_snd.eventually (hT.mem_nhds hpT)] with p hp
        exact mem_chartTransition_source (i a) (θ p.1) (hθ p.1).2.2.1
          ((hθ p.1).2.2.2.2.1 hp))
      ?_ ?_ ?_
    · simpa only [transition_apply] using has _ hpT
    · simpa only [transition_symm_apply, hcenter] using hbs _ hpS
    · simpa only [hcenter] using
        (shift_convergence (hconv _ (hSχ hpS)) N₀).of_le (by decide : 2 ≤ 3)
  have hnear : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝[D] x,
      e (v p.1 p.2) ∈ Q ∧ g p.1 p.2 ∈ T :=
    (hvlim.eventually (hQ.mem_nhds hpQ)).and (hgval.eventually (hT.mem_nhds hpT))
  obtain ⟨P, hP, V, hV, hlocal⟩ := eventually_prod_iff.1 hnear
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hP
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  let ρ := min r s / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hs)
  let U := ball x ρ
  let K := HP ∩ closedBall x ρ
  let D' := HP ∩ U
  have hK : IsCompact K := (isCompact_closedBall x ρ).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
    inter_subset_right
  have hKΩ : K ⊆ D := fun z hz ↦ ⟨hz.1, hsΩ
    (closedBall_subset_ball ((half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)) hz.2)⟩
  have hsub : D' ⊆ D := fun z hz ↦ hKΩ ⟨hz.1, ball_subset_closedBall hz.2⟩
  have hD' : UniqueDiffOn ℝ D' := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hxD' : x ∈ D' := ⟨hx₀.ge, mem_ball_self hρ⟩
  have hn : 𝓝[D'] x = 𝓝[D] x := by
    rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds x hρ)),
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hΩ.mem_nhds hx))]
  have hl (n : ℕ) (z : ℂ) (hz : z ∈ D') :
      e (v (n + N₁) z) ∈ Q ∧ g (n + N₁) z ∈ T := by
    apply hlocal (hN₁ _ (Nat.le_add_left _ _))
    exact hrV ⟨ball_subset_ball
      ((half_le_self (lt_min hr hs).le).trans (min_le_left _ _)) hz.2, hsub hz⟩
  have hsrc (n : ℕ) (z : ℂ) (hz : z ∈ D') : v (n + N₁) z ∈ (θ (n + N₁)).source :=
    (hqc _ _ (hl n z hz).1).1
  have hqD : Tendsto (fun p : ℕ × ℂ ↦ fderiv ℝ (q (p.1 + N₁))
      (e (v (p.1 + N₁) p.2))) (atTop ×ˢ 𝓝[D'] x)
      (𝓝 (fderiv ℝ q₀ (e (i a)))) := by
    rw [hn]
    exact ((hqconv.tendsto_fderiv (by decide)).comp
      (tendsto_fst.prodMk hvlim)).comp
        ((show StrictMono (fun n : ℕ ↦ n + N₁) from
          fun _ _ h ↦ Nat.add_lt_add_right h _).tendsto_atTop.prodMap tendsto_id)
  have hbD : Tendsto (fun p : ℕ × ℂ ↦ fderiv ℝ (e ∘ (θ (p.1 + N₁)).symm)
      (g (p.1 + N₁) p.2)) (atTop ×ˢ 𝓝[D'] x)
      (𝓝 (fderiv ℝ (e ∘ ψ₀.symm) (ψ₀ (i a)))) := by
    rw [hn]
    exact ((hbconv.tendsto_fderiv (by decide)).comp
      (tendsto_fst.prodMk hgval)).comp
        ((show StrictMono (fun n : ℕ ↦ n + N₁) from
          fun _ _ h ↦ Nat.add_lt_add_right h _).tendsto_atTop.prodMap tendsto_id)
  obtain ⟨C, hC⟩ := hbd K hK hKΩ
  have heq : EquicontinuousWithinAt
      (fun n ↦ fderivWithin ℝ (e ∘ v (n + N₁)) D') D' x :=
    equicontinuousWithinAt_embedded_derivatives_of_moving_adapted_coordinates
      isOpen_ball (mem_ball_self hρ) hx₀
      (fun n ↦ (hF _).mono hsub)
      (fun n z hz ↦ (hq _).contDiffAt (hQ.mem_nhds (hl n z hz).1))
      (fun n z hz ↦ (hbsm _).contDiffAt (hT.mem_nhds (hl n z hz).2))
      (fun n z hz ↦ (hqc _ _ (hl n z hz).1).2.symm)
      (fun n z hz ↦ congrArg e ((θ (n + N₁)).left_inv (hsrc n z hz))) hqD hbD
      (fun n z hz ↦ by
        have h := (hθ (n + N₁)).1.contDiffOn_chartPushforward
        rw [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] at h
        exact (h.contDiffAt ((θ (n + N₁)).open_target.mem_nhds
          ((θ (n + N₁)).map_source (hsrc n z hz)))).of_le (by decide))
      (shift_convergence (hAconv.of_le (by decide : 1 ≤ 2)) N₁)
      (fun n z hz ↦ chart_cauchyRiemann (θ (n + N₁)) (J ((n + N₁) + N₀)) hD'
        ((hu _).mono hsub) (hsrc n) (fun z hz ↦ by
          rw [mfderivWithin_inter (isOpen_ball.mem_nhds hz.2)]
          exact hCR _ z (hsub hz)) z hz)
      (fun n z hz w ↦ by
        have hi : 0 < z.im := hz.1
        have hzt : z ∈ D' := ⟨hi.le, hz.2⟩
        have ht := (θ (n + N₁)).map_source (hsrc n z hzt)
        have h := ContMDiffAlmostComplexStructure.chartPushforward_apply_chartPushforward_apply
            ((J ((n + N₁) + N₀)).toContMDiff 3)
            (θ (n + N₁)).toOpenPartialHomeomorph ht
            ((θ (n + N₁)).mdifferentiableAt (by norm_num)
              ((θ (n + N₁)).symm.map_source ht))
            ((θ (n + N₁)).symm.mdifferentiableAt (by norm_num) ht) w
        simpa only [A, g, Function.comp_apply,
          SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using h)
      (fun n z hz hz₀ ↦ ((hθ (n + N₁)).1.isImage.apply_mem_iff
        (hsrc n z ⟨hz₀.ge, hz⟩)).2 (huL _ z (hsub ⟨hz₀.ge, hz⟩).2 hz₀))
      (fun n z hz hz₀ w ↦ by
        have hzt : z ∈ D' := ⟨hz₀.ge, hz⟩
        have hzero := ((hθ (n + N₁)).1.isImage.apply_mem_iff
          (hsrc n z hzt)).2 (huL _ z (hsub hzt).2 hz₀)
        have h := (hθ (n + N₁)).1.chartPushforward_of_snd_eq_zero
          _ ((θ (n + N₁)).map_source (hsrc n z hzt)) hzero
        rw [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] at h
        exact DFunLike.congr_fun h w)
      (fun n z hz ↦ by
        rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2)]
        exact hC _ z ⟨hz.1, ball_subset_closedBall hz.2⟩)
      (by
        change Tendsto (fun p : ℕ × ℂ ↦ g (p.1 + N₁) p.2)
          (atTop ×ˢ 𝓝[D'] x) (𝓝 (ψ₀ (i a)))
        rw [hn]
        exact hgval.comp ((show StrictMono (fun n : ℕ ↦ n + N₁) from
          fun _ _ h ↦ Nat.add_lt_add_right h _).tendsto_atTop.prodMap tendsto_id))
  have htail : EquicontinuousWithinAt
      (fun n ↦ fderivWithin ℝ (e ∘ v (n + N₁)) HP) D x := by
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at heq ⊢
    intro ε hε
    filter_upwards [hn ▸ heq ε hε, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds x hρ)] with z hz hzD hzU n
    have hh := hz n
    change dist (fderivWithin ℝ (e ∘ v (n + N₁)) (HP ∩ ball x ρ) x)
      (fderivWithin ℝ (e ∘ v (n + N₁)) (HP ∩ ball x ρ) z) < ε at hh
    simpa only [fderivWithin_inter (isOpen_ball.mem_nhds hxD'.2),
      fderivWithin_inter (isOpen_ball.mem_nhds hzU)] using hh
  exact equicontinuousWithinAt_of_tail
    (equicontinuousWithinAt_of_tail htail (fun n ↦ hFc (n + N₀))) hFc

end JainFirst.HigherConvergence
