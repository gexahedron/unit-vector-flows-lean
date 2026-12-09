module

public import JainFirst.StripBubble3ManifoldJets
public import JainFirst.StripBubble3Regularity
public import JainFirst.StripBubble3Tangent
public import JainFirst.StableExtraction3Exhaustion
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# C¹ plane extraction for domain-dependent structures

Eventual compact gradient bounds on exhausting solution windows give a value
subsequence. The domain-dependent jet estimate proves regularity of that limit
and convergence in the actual tangent bundle, without a supplied C¹ limit.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

private theorem closedBall_uniqueDiff {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall (0 : ℂ) r) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ hr.ne']
    exact nonempty_ball.2 hr)

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- Domain-dependent solutions on exhausting plane windows have an actual C¹
subsequence when their embedded first derivatives are locally eventually bounded.
No limiting map, higher-jet bound or tangent-bundle convergence is an input. -/
theorem exists_C1_plane_limit_of_domain_derivative_bounds
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {J : ℕ → ℂ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hA : ∀ n p, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target))
    (hconv : ∀ p k, ∀ q ∈ univ ×ˢ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart p a.2)
        (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q)
    {u : ℕ → ℂ → M}
    (hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ) + 2),
        mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z Complex.I =
          J n z (u n z) (mfderiv 𝓘(ℝ, ℂ) Iₘ (u n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u n) z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff 𝓘(ℝ, ℂ) Iₘ 1 v ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop ∧
      (∀ z a, Tendsto (fun n ↦
        (⟨u (σ n) z, mfderiv 𝓘(ℝ, ℂ) Iₘ (u (σ n)) z a⟩ : TangentBundle Iₘ M)) atTop
          (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z a⟩)) ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (σ n)))
        (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
        (v ⁻¹' (extChartAt Iₘ p).source) := by
  let S (m : ℕ) := closedBall (0 : ℂ) ((m : ℝ) + 1)
  let U (m : ℕ) := ball (0 : ℂ) ((m : ℝ) + 2)
  have hSU (m : ℕ) : S m ⊆ U m := closedBall_subset_ball (by linarith)
  have huniq (m : ℕ) : UniqueDiffOn ℝ (S m) := closedBall_uniqueDiff (by positivity)
  have hcompact : ∀ m : ℕ, ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ e ∘ u (n + N)) (univ ∩ closedBall 0 m) ∧
      ∀ x ∈ univ ∩ closedBall 0 m, ∃ Q, IsCompact Q ∧
        ∀ n, (e ∘ u (n + N)) x ∈ Q := by
    intro m
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    have hn (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
    have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ u (n + N)) (U m) :=
      contMDiffOn_iff_contDiffOn.1
        (he'.contMDiff.comp_contMDiffOn (hn n).1)
    have hd (n : ℕ) (z : ℂ) (hz : z ∈ S m) :=
      ((hf n).contDiffAt (isOpen_ball.mem_nhds (hSU m hz))).differentiableAt (by norm_num)
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ S m) :
        ‖fderivWithin ℝ (e ∘ u (n + N)) (S m) z‖ ≤ C := by
      rw [fderivWithin_eq_fderiv (huniq m z hz) (hd n z hz)]
      exact ((hn n).2 z (hSU m hz)).2
    have hequi := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
      isClosed_closedBall (convex_closedBall _ _)
      (fun n z hz ↦ (hd n z hz).differentiableWithinAt)
      (fun K _ hKS ↦ ⟨C, fun n z hz ↦ hb n z (hKS hz)⟩)
    refine ⟨N, hequi.mono (fun z hz ↦ ?_), fun x _ ↦
      ⟨range e, isCompact_range he.continuous, fun n ↦ mem_range_self _⟩⟩
    exact mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.2).trans (by linarith))
  obtain ⟨φ, w, hφ, hw, hlim⟩ :=
    StableExtraction.exists_locallyUniformlyOn_subseq_of_exhausting_equicontinuity
      (f := fun n ↦ e ∘ u n) isClosed_univ hcompact
  have hw' : Continuous w := continuousOn_univ.1 hw
  have hlim' := tendstoLocallyUniformlyOn_univ.1 hlim
  have hwM : MapsTo w univ (range e) := fun z hz ↦
    (isCompact_range he.continuous).isClosed.mem_of_tendsto (hlim.tendsto_at hz)
      (Eventually.of_forall fun n ↦ mem_range_self (u (φ n) z))
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w
  have hev : e ∘ v = w := funext fun z ↦ invFun_eq (hwM (mem_univ z))
  have hlimv : TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop := by
    rwa [hev]
  have hvc : Continuous v := he.isInducing.continuous_iff.2 (by rwa [hev])
  have hvval (z : ℂ) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
    he.isInducing.tendsto_nhds_iff.2
      ((tendstoLocallyUniformlyOn_univ.2 hlimv).tendsto_at (mem_univ z))
  have hjoint (z : ℂ) : Tendsto (fun q : ℕ × ℂ ↦ e (u (φ q.1) q.2))
      (atTop ×ˢ 𝓝 z) (𝓝 (e (v z))) := by
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
      (mem_univ z) (tendstoLocallyUniformlyOn_univ.2 hlimv)
      ((he.continuous.comp hvc).continuousWithinAt)
    simpa only [nhdsWithin_univ, Function.comp_def] using h
  have hdata (m : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ n,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u (φ (n + N))) (U m) ∧
      ∀ z ∈ U m, mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z Complex.I =
        J (φ (n + N)) z (u (φ (n + N)) z)
          (mfderiv 𝓘(ℝ, ℂ) Iₘ (u (φ (n + N))) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u (φ (n + N))) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hC)
    exact ⟨N, C, fun n ↦ hN (n + N) (Nat.le_add_left _ _)⟩
  choose N C hN using hdata
  have hs (m : ℕ) : StrictMono (fun n : ℕ ↦ n + N m) :=
    fun _ _ h ↦ Nat.add_lt_add_right h _
  have hO (p : M) : IsOpen (v ⁻¹' (extChartAt Iₘ p).source) :=
    (isOpen_extChartAt_source p).preimage hvc
  have hbounds (p : M) (x : ℂ) (hx : v x ∈ (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ closedBall x r,
        ‖iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (φ n)) z‖ ≤ B := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxU : x ∈ U m := mem_ball_zero_iff.2 (by linarith)
    have hc (k : ℕ) (q : ℂ × E) (hq : q ∈ univ ×ˢ (extChartAt Iₘ p).target) :
        TendstoContDiffAt ℝ k
          (fun n (a : ℂ × E) ↦ (J (φ (n + N m)) a.1).inChart p a.2)
          (fun a : ℂ × E ↦ J₀.inChart p a.2) atTop q :=
      tendstoContDiffAt_iff.2 fun i hi ↦
        ((hconv p k q hq).tendsto_iteratedFDeriv hi).comp
          ((hφ.comp (hs m)).tendsto_atTop.prodMap tendsto_id)
    have hA₀ : ContDiffOn ℝ ∞ (fun a : ℂ × E ↦ J₀.inChart p a.2)
        (univ ×ˢ (extChartAt Iₘ p).target) :=
      (J₀.contDiffOn_inChart p).comp contDiffOn_snd (fun _ hq ↦ hq.2)
    obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
      he he' isOpen_ball hxU (fun n ↦ (hN m n).1)
      (fun n z hz ↦ ((hN m n).2 z hz).1) p (v x) hx
      (fun n ↦ hA (φ (n + N m)) p) hA₀ hc
      (fun K hK hKU ↦ ⟨C m, fun n z hz ↦ ((hN m n).2 z (hKU hz)).2⟩)
      ((hjoint x).comp ((hs m).tendsto_atTop.prodMap tendsto_id))
    refine ⟨r, hr, fun k ↦ ?_⟩
    obtain ⟨B, hB⟩ := hb k
    obtain ⟨L, hL⟩ := eventually_atTop.1 hB
    refine ⟨B, (eventually_ge_atTop (L + N m)).mono fun n hn z hz ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (show N m ≤ n by omega)] using
      hL (n - N m) (by omega) z hz
  have hsm (p : M) (x : ℂ) (hx : v x ∈ (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (extChartAt Iₘ p ∘ u (φ n)) (ball x r) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxU : x ∈ U m := mem_ball_zero_iff.2 (by linarith)
    have hvM : Tendsto (fun q : ℕ × ℂ ↦ u (φ q.1) q.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := he.isInducing.tendsto_nhds_iff.2 (hjoint x)
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := Iₘ) p).mem_nhds hx))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV.and (isOpen_ball.mem_nhds hxU))
    obtain ⟨B, hB⟩ := hlocal m
    refine ⟨r, hr, ?_⟩
    filter_upwards [hP, hφ.tendsto_atTop.eventually hB] with n hn hnu
    have hχ : ContMDiffOn Iₘ 𝓘(ℝ, E) ∞ (extChartAt Iₘ p)
        (extChartAt Iₘ p).source := by
      simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := Iₘ) (x := p))
    exact contMDiffOn_iff_contDiffOn.1
      (hχ.comp
        (hnu.1.mono (fun z hz ↦ (hrV hz).2))
        (fun z hz ↦ hnear hn (hrV hz).1))
  have hpoint (p : M) (z : ℂ) (hz : v z ∈ (extChartAt Iₘ p).source) :
      Tendsto (fun n ↦ extChartAt Iₘ p (u (φ n) z)) atTop
        (𝓝 (extChartAt Iₘ p (v z))) :=
    ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hz)).tendsto.comp (hvval z)
  have hreg (p : M) : ContDiffOn ℝ 1 (extChartAt Iₘ p ∘ v)
      (v ⁻¹' (extChartAt Iₘ p).source) :=
    HigherConvergence.contDiffOn_one_of_local_jet_bounds (hO p)
      (hpoint p) (hsm p) (hbounds p)
  have hjets (p : M) (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ u (φ n)))
      (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
      (v ⁻¹' (extChartAt Iₘ p).source) := by
    have h := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      (D := univ) isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ))
      uniqueDiffOn_univ (by simp) (hO p)
      (fun z hz ↦ hpoint p z hz.2)
      (fun x hx ↦ by simpa only [univ_inter, Function.comp_def] using hsm p x hx.2)
      (fun x hx ↦ by
        simpa only [univ_inter, iteratedFDerivWithin_univ, Function.comp_def] using
          hbounds p x hx.2) k
    simpa only [univ_inter, iteratedFDerivWithin_univ, Function.comp_def] using h
  have hv : ContMDiff 𝓘(ℝ, ℂ) Iₘ 1 v := by
    intro x
    let p := v x
    let χ := extChartAt Iₘ p
    have hx : x ∈ v ⁻¹' χ.source := mem_extChartAt_source p
    have hχv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (χ ∘ v) x :=
      ((hreg p).contDiffAt ((hO p).mem_nhds hx)).contMDiffAt
    have hi := ((contMDiffOn_extChartAt_symm (I := Iₘ) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hx))).comp x hχv
    apply hi.congr_of_eventuallyEq
    filter_upwards [(hO p).mem_nhds hx] with z hz
    exact (χ.left_inv hz).symm
  refine ⟨φ, v, hφ, hv, hlimv, ?_, hjets⟩
  intro z a
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hzU : z ∈ U m := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨B, hB⟩ := hlocal m
  apply tendsto_tangent_of_chart_derivatives
    ((hφ.tendsto_atTop.eventually hB).mono fun n hn ↦
      (hn.1.contMDiffAt (isOpen_ball.mem_nhds hzU)).mdifferentiableAt (by simp))
    (hv.mdifferentiable (by simp) z) (hvval z)
  exact (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
    (hjets (v z) 1)).tendsto_at (mem_extChartAt_source (v z))

end JainFirst.StripCompactness
