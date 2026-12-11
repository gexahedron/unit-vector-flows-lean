module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingWindows
public import JainFirst.Unconditional.CrossBlock.Compactness.PlaneLimit
public import JainFirst.StripBubbleFlowJetTransport
public import JainFirst.StripBubble4Regularity
import all JainFirst.StripBubble3ManifoldJets
import all JainFirst.StripCompactnessRescaling

/-! Whole-plane C∞ compactness for the actual graph rescalings of a
continuation strip. Outside an eventual compact source window an arbitrary
value in the same compact set is used only to invoke Arzelà–Ascoli. Every
convergence conclusion is then read back on the literal original maps. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness CrossBlock.Confined

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Ic" => 𝓘(ℝ,ℂ)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual whole-plane graph limit retains the normalized nonzero
derivative, graph equation, compact target, and all literal graph jets. -/
theorem exists_smooth_plane_graph_limit_of_normalized
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (J : SmoothAlmostComplexStructure I M)
    {w : ℕ → ℂ → M} {z₀ : ℂ}
    (hw : ∀ n, ContMDiffOn Ic I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv Ic I (w n) z Complex.I = J (w n z) (mfderiv Ic I (w n) z (1 : ℂ)))
    {K : Set M} (hK : IsCompact K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hc : Tendsto c atTop (𝓝 z₀))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (_hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiff Ic I ∞ v ∧
      (∀ z, mfderiv Ic I v z Complex.I = J (v z) (mfderiv Ic I v z (1 : ℂ))) ∧
      ‖fderiv ℝ (e ∘ v) 0‖ = 1 ∧ (∀ z, v z ∈ K) ∧
      TendstoLocallyUniformly
        (fun n ↦ e ∘ w (σ n) ∘ StableExtraction.planeRescale (c (σ n)) (ε (σ n)))
        (e ∘ v) atTop ∧
      (∀ z a, Tendsto (fun n ↦
        (⟨w (σ n) (StableExtraction.planeRescale (c (σ n)) (ε (σ n)) z),
          mfderiv Ic I (w (σ n) ∘ StableExtraction.planeRescale (c (σ n)) (ε (σ n))) z a⟩ :
          TangentBundle I M)) atTop (𝓝 ⟨v z,mfderiv Ic I v z a⟩)) ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k
          (extChartAt I p ∘ w (σ n) ∘ StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop (v ⁻¹' (extChartAt I p).source) := by
  classical
  let a (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let raw (n : ℕ) := w n ∘ a n
  have hlocal (r : ℝ) : ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 r,
      (a n z).im ∈ Ioo (0 : ℝ) 1 ∧ dist (c n) (a n z) ≤ ε n * R n ∧
      a n z ∈ complexStrip ∩ ball z₀ 1 ∧ raw n z ∈ K := by
    filter_upwards [planeAffine_hofer_windows hε hb ht hR r,
      hc.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)),
      hShrink.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hcn hsn z hz
    obtain ⟨hS,hD⟩ := hn z hz
    have hball : a n z ∈ ball z₀ 1 := by
      have h := dist_triangle (a n z) (c n) z₀
      rw [dist_comm (a n z) (c n)] at h
      change dist (a n z) z₀ < 1
      linarith
    have hs : a n z ∈ complexStrip ∩ ball z₀ 1 :=
      ⟨Ioo_subset_Icc_self hS,hball⟩
    exact ⟨hS,hD,hs,hConf n hs⟩
  obtain ⟨n₀,hn₀⟩ := (hlocal 1).exists
  let x₀ := raw n₀ 0
  have hx₀ : x₀ ∈ K := (hn₀ 0 (mem_closedBall_self zero_le_one)).2.2.2
  let u (n : ℕ) (z : ℂ) : M := if raw n z ∈ K then raw n z else x₀
  have huK (n : ℕ) (z : ℂ) : u n z ∈ K := by
    dsimp only [u]
    split_ifs with h <;> assumption
  have hAgree {r : ℝ} {n : ℕ}
      (hn : ∀ z ∈ closedBall 0 r, raw n z ∈ K) : EqOn (u n) (raw n) (ball 0 r) :=
    fun z hz ↦ ite_eq_left (hn z (ball_subset_closedBall hz))
  have hData : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn Ic I ∞ (u n) (ball 0 ((m : ℝ)+2)) ∧
      ∀ z ∈ ball 0 ((m : ℝ)+2),
        mfderiv Ic I (u n) z Complex.I = J (u n z) (mfderiv Ic I (u n) z (1 : ℂ)) ∧
        ‖fderiv ℝ (e ∘ u n) z‖ ≤ C := by
    intro m
    refine ⟨2,?_⟩
    filter_upwards [hlocal ((m : ℝ)+2),hScale] with n hn hsn
    let B := ball (0 : ℂ) ((m : ℝ)+2)
    have hB : IsOpen B := isOpen_ball
    have hm : MapsTo (a n) B (complexStrip ∩ ball z₀ 1) :=
      fun z hz ↦ (hn z (ball_subset_closedBall hz)).2.2.1
    have ha : ContDiff ℝ ∞ (a n) := by
      change ContDiff ℝ ∞ (fun z : ℂ ↦ c n + ε n • z)
      fun_prop
    have hs : ContMDiffOn Ic I ∞ (raw n) B :=
      (hw n).comp ha.contMDiff.contMDiffOn hm
    have heq : EqOn (u n) (raw n) B := hAgree (fun z hz ↦ (hn z hz).2.2.2)
    refine ⟨hs.congr (fun z hz ↦ heq hz),?_⟩
    intro z hz
    have hN : B ∈ 𝓝 z := hB.mem_nhds hz
    have heu : u n =ᶠ[𝓝 z] raw n := eventually_of_mem hN (fun _ h ↦ heq h)
    have hF : e ∘ u n =ᶠ[𝓝 z] e ∘ raw n := heu.fun_comp e
    obtain ⟨hEq,hD⟩ := rescaled_graph_window_equation_and_derivative he'.contMDiff isOpen_ball
      (hw n) (hCR n) hz (hB.uniqueDiffOn z hz) hm
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
    rw [mfderivWithin_of_mem_nhds hN] at hEq
    rw [fderivWithin_of_mem_nhds hN,
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
      norm_real,Real.norm_eq_abs,abs_of_pos (hε n)] at hD
    refine ⟨?_,?_⟩
    · rw [heu.eq_of_nhds,heu.mfderiv_eq]
      exact hEq
    · rw [hF.fderiv_eq,hD,mul_comm]
      exact hsn.2 _ (hm hz).1 (hn z (ball_subset_closedBall hz)).2.1
  have hA (p : M) : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ J.inChart p q.2)
      (univ ×ˢ (extChartAt I p).target) :=
    (J.contDiffOn_inChart p).comp contDiffOn_snd (fun _ hq ↦ hq.2)
  obtain ⟨σ,v,hσ,hv,hval,hTan,hJets,hvK⟩ :=
    exists_C1_plane_limit_of_domain_derivative_bounds_confined he he' hK
      (J := fun _ _ ↦ J) (J₀ := J) (fun _ ↦ hA)
      (fun p k q hq ↦ (((hA p).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hq)).of_le
          (by simp : (k : ℕ∞ω) ≤ ∞)).tendstoContDiffAt_const) huK hData
  have hEqNear (z : ℂ) : ∀ᶠ n in atTop, u (σ n) =ᶠ[𝓝 z] raw (σ n) := by
    filter_upwards [hσ.tendsto_atTop.eventually (hlocal (‖z‖ + 1))] with n hn
    exact eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one ‖z‖)))
      (fun q hq ↦ hAgree (fun y hy ↦ (hn y hy).2.2.2) hq)
  have hvCR (z : ℂ) :
      mfderiv Ic I v z Complex.I = J (v z) (mfderiv Ic I v z (1 : ℂ)) := by
    let JJ (p : TangentBundle I M) : TangentBundle I M := ⟨p.1,J p.1 p.2⟩
    have hId : ContMDiff I.tangent I.tangent ∞ (id : TangentBundle I M → TangentBundle I M) := contMDiff_id
    have hJJ : Continuous JJ := (J.contMDiff_apply hId).continuous
    obtain ⟨m,hm⟩ := exists_nat_gt ‖z‖
    obtain ⟨C,hC⟩ := hData m
    have hEq : ∀ᶠ n in atTop,
        (⟨u (σ n) z,mfderiv Ic I (u (σ n)) z Complex.I⟩ : TangentBundle I M) =
          JJ ⟨u (σ n) z,mfderiv Ic I (u (σ n)) z (1 : ℂ)⟩ := by
      filter_upwards [hσ.tendsto_atTop.eventually hC] with n hn
      rw [(hn.2 z (mem_ball_zero_iff.2 (by linarith))).1]
    have h := tendsto_nhds_unique_of_eventuallyEq (hTan z Complex.I)
      ((hJJ.tendsto _).comp (hTan z (1 : ℂ))) hEq
    exact congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) h
  have hvSmooth : ContMDiff Ic I ∞ v := contMDiffOn_univ.1
    (Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation J isOpen_univ hv.contMDiffOn
      (fun z _ ↦ hvCR z))
  have hNrm : ∀ᶠ n in atTop, ‖fderiv ℝ (e ∘ u (σ n)) 0‖ = 1 := by
    filter_upwards [hEqNear 0,hσ.tendsto_atTop.eventually hScale,
      hσ.tendsto_atTop.eventually (hlocal 1)] with n hn hsn han
    have hm : MapsTo (a (σ n)) (ball 0 1) (complexStrip ∩ ball z₀ 1) :=
      fun z hz ↦ (han z (ball_subset_closedBall hz)).2.2.1
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
    have hdiff := (rescaled_graph_window_equation_and_derivative he'.contMDiff isOpen_ball
      (hw (σ n)) (hCR (σ n)) h0 (isOpen_ball.uniqueDiffOn 0 h0) hm
      (StableExtraction.hasDerivAt_planeRescale (c (σ n)) (ε (σ n)) 0).differentiableAt).2
    rw [fderivWithin_of_mem_nhds (ball_mem_nhds _ one_pos),
      (StableExtraction.hasDerivAt_planeRescale (c (σ n)) (ε (σ n)) 0).deriv,
      norm_real,Real.norm_eq_abs,abs_of_pos (hε (σ n))] at hdiff
    rw [(hn.fun_comp e).fderiv_eq,show e ∘ raw (σ n) = _ from rfl,hdiff,mul_comm]
    simpa only [a,StableExtraction.planeRescale,smul_zero,add_zero] using hsn.1
  have hDiff : ∀ᶠ n in atTop, MDifferentiableAt Ic I (u (σ n)) 0 := by
    obtain ⟨_,hH⟩ := hData 0
    filter_upwards [hσ.tendsto_atTop.eventually hH] with n hn
    exact (hn.1.contMDiffAt (ball_mem_nhds _ (by norm_num))).mdifferentiableAt (by simp)
  have hV0 : Tendsto (fun n ↦ u (σ n) 0) atTop (𝓝 (v 0)) :=
    he.isInducing.tendsto_nhds_iff.2
      ((tendstoLocallyUniformlyOn_univ.2 hval).tendsto_at (mem_univ _))
  have hD := tendsto_comp_fderiv_of_chart_derivatives he'.contMDiff hDiff
    (hv.mdifferentiable (by simp) 0) hV0
    ((HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
      (hJets (v 0) 1)).tendsto_at (mem_extChartAt_source (v 0)))
  have hNorm : ‖fderiv ℝ (e ∘ v) 0‖ = 1 :=
    tendsto_nhds_unique hD.norm (tendsto_const_nhds.congr' (hNrm.mono fun _ h ↦ h.symm))
  refine ⟨σ,v,hσ,hvSmooth,hvCR,hNorm,hvK,?_,?_,?_⟩
  · apply tendstoLocallyUniformlyOn_univ.1
    rw [tendstoLocallyUniformlyOn_iff_filter]
    intro z hz
    apply ((tendstoLocallyUniformlyOn_iff_filter.1 (tendstoLocallyUniformlyOn_univ.2 hval)) z hz).congr
    rw [eventually_prod_iff]
    refine ⟨_,hσ.tendsto_atTop.eventually (hlocal (‖z‖ + 1)),(fun q : ℂ ↦ q ∈ ball (0 : ℂ) (‖z‖ + 1)),?_,?_⟩
    · exact nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one _)))
    · intro n hn q hq
      exact congrArg e (hAgree (fun x hx ↦ (hn x hx).2.2.2) hq)
  · intro z b
    apply (hTan z b).congr'
    filter_upwards [hEqNear z] with n hn
    change (⟨u (σ n) z,mfderiv Ic I (u (σ n)) z b⟩ : TangentBundle I M) =
      ⟨raw (σ n) z,mfderiv Ic I (raw (σ n)) z b⟩
    refine TotalSpace.ext hn.eq_of_nhds ?_
    rw [hn.mfderiv_eq]
    rfl
  · intro p k
    have h := tendstoLocallyUniformlyOn_within_jets_congr_local
      (S := (univ : Set ℂ)) (T := v ⁻¹' (extChartAt I p).source) (subset_univ _)
      (f := fun n ↦ extChartAt I p ∘ u (σ n))
      (g := fun n ↦ extChartAt I p ∘ raw (σ n)) (by
        intro z hz
        refine ⟨1,one_pos,?_⟩
        filter_upwards [hσ.tendsto_atTop.eventually (hlocal (‖z‖ + 1))] with n hn
        intro q hq
        have hq' : q ∈ ball 0 (‖z‖ + 1) := by
          rw [mem_ball_zero_iff]
          have hD : dist q z < 1 := hq.2
          have hh := dist_triangle q z 0
          rw [dist_zero_right,dist_zero_right] at hh
          linarith
        exact congrArg (extChartAt I p) (hAgree (fun y hy ↦ (hn y hy).2.2.2) hq')) (by
          intro j
          simpa only [iteratedFDerivWithin_univ] using hJets p j)
    simpa only [iteratedFDerivWithin_univ,raw,a,Function.comp_assoc] using h k

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_smooth_plane_graph_limit_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_smooth_plane_graph_limit_of_normalized
