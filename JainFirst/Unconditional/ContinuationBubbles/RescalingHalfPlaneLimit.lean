module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingWindows
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit
public import JainFirst.StripBubbleFlowJetTransport
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Closed-edge C∞ compactness through the original continuation graph.
One fixed tame graph structure and its actual fixed product Lagrangian
are used. The C¹ normalization survives at the moving maximum, including
when its rescaled distance to the boundary converges to zero. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness CrossBlock.Confined

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Both finite-distance branches use the identical closed-half-plane
analytics, with the signed original upper/lower affine source reading. -/
theorem exists_smooth_halfPlane_graph_limit_of_normalized
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
    {j : N → M} (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
    (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
    (upper : Bool) {w : ℕ → ℂ → M} {z₀ : ℂ}
    (hw : ∀ n, ContMDiffOn Ic I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {q : ℂ | q.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv Ic I (w n) z Complex.I = J (w n z) (mfderiv Ic I (w n) z (1 : ℂ)))
    (hTrace : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 →
      z.im = (if upper then 1 else 0) → w n z ∈ range j)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    {b : ℝ} (hb : 0 ≤ b)
    (hGap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧ ContMDiffOn Ic I ∞ v HP ∧
      (∀ z ∈ HP, mfderivWithin Ic I v HP z Complex.I =
        J (v z) (mfderivWithin Ic I v HP z (1 : ℂ))) ∧
      (∀ z, z.im = 0 → v z ∈ range j) ∧
      ‖fderivWithin ℝ (e ∘ v) HP ((b : ℂ) * Complex.I)‖ = 1 ∧ MapsTo v HP K ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ w (σ n) ∘ boundaryAffine upper (c (σ n)).re (ε (σ n)))
        (e ∘ v) atTop HP ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ w (σ n) ∘ boundaryAffine upper (c (σ n)).re (ε (σ n))) HP)
        (fderivWithin ℝ (e ∘ v) HP) atTop HP ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ w (σ n) ∘ boundaryAffine upper (c (σ n)).re (ε (σ n))) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) HP) atTop
        (HP ∩ v ⁻¹' (extChartAt I p).source) := by
  classical
  let a (n : ℕ) := boundaryAffine upper (c n).re (ε n)
  let raw (n : ℕ) := w n ∘ a n
  let p (n : ℕ) := boundaryHoferPoint upper (c n) (ε n)
  let p₀ : ℂ := (b : ℂ) * Complex.I
  have hp (n : ℕ) : p n ∈ HP := boundaryHoferPoint_mem upper (hcS n) (hε n)
  have hp₀ : p₀ ∈ HP := by simp [p₀,boundaryHalfPlane,hb]
  have hpL : Tendsto p atTop (𝓝 p₀) :=
    (continuous_ofReal.tendsto b |>.comp hGap).mul_const Complex.I
  have hEdge (n : ℕ) (z : ℂ) (hz : z.im = 0) :
      (a n z).im = if upper then 1 else 0 := by
    cases upper <;> simp [a,boundaryAffine,hz]
  have hlocal (r : ℝ) : ∀ᶠ n in atTop, ∀ z ∈ HP ∩ closedBall 0 r,
      a n z ∈ complexStrip ∩ ball z₀ 1 ∧ dist (c n) (a n z) ≤ ε n * R n ∧ raw n z ∈ K := by
    filter_upwards [boundaryAffine_hofer_windows upper hcS hε hε₀ hR hGap r,
      hc.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)),
      hShrink.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hcn hsn z hz
    obtain ⟨hS,hD⟩ := hn z hz
    have hball : a n z ∈ ball z₀ 1 := by
      have h := dist_triangle (a n z) (c n) z₀
      rw [dist_comm (a n z) (c n)] at h
      change dist (a n z) z₀ < 1
      linarith
    exact ⟨⟨hS,hball⟩,hD,hConf n ⟨hS,hball⟩⟩
  have h0 : (0 : ℂ) ∈ HP ∩ closedBall 0 1 := ⟨by simp [boundaryHalfPlane],mem_closedBall_self zero_le_one⟩
  obtain ⟨n₀,hn₀⟩ := (hlocal 1).exists
  let x₀ := raw n₀ 0
  have hxK : x₀ ∈ K := (hn₀ 0 h0).2.2
  have hxL : x₀ ∈ range j := hTrace n₀ _ (hn₀ 0 h0).1 (hEdge n₀ 0 (by simp))
  let u (n : ℕ) (z : ℂ) : M :=
    if raw n z ∈ K ∧ (z.im = 0 → raw n z ∈ range j) then raw n z else x₀
  have huK (n : ℕ) (z : ℂ) (_ : z ∈ HP) : u n z ∈ K := by
    dsimp only [u]
    split_ifs with h
    · exact h.1
    · exact hxK
  have huL (n : ℕ) (z : ℂ) (hz : z.im = 0) : u n z ∈ range j := by
    dsimp only [u]
    split_ifs with h
    · exact h.2 hz
    · exact hxL
  have hAgree {r : ℝ} {n : ℕ}
      (hn : ∀ z ∈ HP ∩ closedBall 0 r, a n z ∈ complexStrip ∩ ball z₀ 1 ∧
        dist (c n) (a n z) ≤ ε n * R n ∧ raw n z ∈ K) :
      EqOn (u n) (raw n) (HP ∩ ball 0 r) := by
    intro z hz
    have h := hn z ⟨hz.1,ball_subset_closedBall hz.2⟩
    exact ite_eq_left ⟨h.2.2,fun he ↦ hTrace n _ h.1 (hEdge n z he)⟩
  have huDiff : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hAffine (n : ℕ) : ContDiff ℝ ∞ (a n) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ ((c n).re : ℂ) + (ε n : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ ((c n).re : ℂ) + Complex.I - (ε n : ℂ) * z)
      fun_prop
  have hAbs (n : ℕ) (z : ℂ) : ‖deriv (a n) z‖ = ε n := by
    rw [(hasDerivAt_boundaryAffine upper (c n).re (ε n) z).deriv]
    cases upper <;> simp [abs_of_pos (hε n)]
  have hRawWindow {r : ℝ} {n : ℕ}
      (hn : ∀ z ∈ HP ∩ closedBall 0 r, a n z ∈ complexStrip ∩ ball z₀ 1 ∧
        dist (c n) (a n z) ≤ ε n * R n ∧ raw n z ∈ K) :
      ContMDiffOn Ic I ∞ (raw n) (HP ∩ ball 0 r) ∧
      ∀ z ∈ HP ∩ ball 0 r,
        (mfderivWithin Ic I (raw n) HP z Complex.I =
          J (raw n z) (mfderivWithin Ic I (raw n) HP z (1 : ℂ))) ∧
        ‖fderivWithin ℝ (e ∘ raw n) HP z‖ =
          ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (a n z)‖ := by
    let S := HP ∩ ball (0 : ℂ) r
    have hS : UniqueDiffOn ℝ S := huDiff.inter isOpen_ball
    have hm : MapsTo (a n) S (complexStrip ∩ ball z₀ 1) :=
      fun z hz ↦ (hn z ⟨hz.1,ball_subset_closedBall hz.2⟩).1
    refine ⟨(hw n).comp (hAffine n).contMDiff.contMDiffOn hm,?_⟩
    intro z hz
    obtain ⟨hEq,hD⟩ := rescaled_graph_window_equation_and_derivative he'.contMDiff isOpen_ball
      (hw n) (hCR n) hz (hS z hz) hm
      (hasDerivAt_boundaryAffine upper (c n).re (ε n) z).differentiableAt
    have hB := isOpen_ball.mem_nhds hz.2
    rw [mfderivWithin_inter hB] at hEq
    rw [fderivWithin_inter hB,hAbs,mul_comm] at hD
    exact ⟨hEq,hD⟩
  have hData : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn Ic I ∞ (u n) (HP ∩ ball 0 ((m : ℝ)+2)) ∧
      ∀ z ∈ HP ∩ ball 0 ((m : ℝ)+2),
        mfderivWithin Ic I (u n) HP z Complex.I =
          J (u n z) (mfderivWithin Ic I (u n) HP z (1 : ℂ)) ∧
        ‖fderivWithin ℝ (e ∘ u n) HP z‖ ≤ C := by
    intro m
    refine ⟨2,?_⟩
    filter_upwards [hlocal ((m : ℝ)+2),hScale] with n hn hsn
    obtain ⟨hs,hD⟩ := hRawWindow hn
    have heq := hAgree hn
    refine ⟨hs.congr (fun z hz ↦ heq hz),?_⟩
    intro z hz
    have heu : u n =ᶠ[𝓝[HP] z] raw n := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)]
        with q hq₁ hq₂
      exact heq ⟨hq₁,hq₂⟩
    have hF := heu.fun_comp e
    obtain ⟨hEq,hNorm⟩ := hD z hz
    refine ⟨?_,?_⟩
    · erw [heu.eq_of_nhdsWithin hz.1,heu.mfderivWithin_eq_of_mem hz.1]
      exact hEq
    · rw [hF.fderivWithin_eq (hF.eq_of_nhdsWithin hz.1),hNorm]
      exact hsn.2 _ (hn z ⟨hz.1,ball_subset_closedBall hz.2⟩).1.1
        (hn z ⟨hz.1,ball_subset_closedBall hz.2⟩).2.1
  have hA (q : M) : ContDiffOn ℝ ∞ (fun x : ℂ × E ↦ J.inChart q x.2)
      (univ ×ˢ (extChartAt I q).target) :=
    (J.contDiffOn_inChart q).comp contDiffOn_snd (fun _ hx ↦ hx.2)
  obtain ⟨σ,v,hσ,hv,hEq,hTr,hval,hder,hJets,hvK⟩ :=
    exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds_confined he he' hK hL hC
      (J := fun _ _ ↦ J) hTame (fun _ ↦ hA)
      (fun q k y hy ↦ (((hA q).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target q)).mem_nhds hy)).of_le
          (by simp : (k : ℕ∞ω) ≤ ∞)).tendstoContDiffAt_const)
      (fun _ _ _ ↦ rfl) huL huK hData
  have hWithin (r : ℝ) (n : ℕ)
      (hn : ∀ z ∈ HP ∩ closedBall 0 r, a (σ n) z ∈ complexStrip ∩ ball z₀ 1 ∧
        dist (c (σ n)) (a (σ n) z) ≤ ε (σ n) * R (σ n) ∧ raw (σ n) z ∈ K)
      (z : ℂ) (hz : z ∈ HP ∩ ball 0 r) :
      e ∘ u (σ n) =ᶠ[𝓝[HP] z] e ∘ raw (σ n) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)]
      with q hq hq'
    exact congrArg e (hAgree hn ⟨hq,hq'⟩)
  have hNorm₁ : ∀ᶠ n in atTop, ‖fderivWithin ℝ (e ∘ u (σ n)) HP (p (σ n))‖ = 1 := by
    let r := ‖p₀‖ + 1
    have hpR : ∀ᶠ n in atTop, ‖p n‖ < r := hpL.norm.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hσ.tendsto_atTop.eventually hpR,hσ.tendsto_atTop.eventually (hlocal r),
      hσ.tendsto_atTop.eventually hScale] with n hpn hn hs
    have hq : p (σ n) ∈ HP ∩ ball 0 r := ⟨hp _,mem_ball_zero_iff.2 hpn⟩
    have heq := hWithin r n hn _ hq
    rw [heq.fderivWithin_eq (heq.eq_of_nhdsWithin hq.1),(hRawWindow hn).2 _ hq |>.2]
    rw [show a (σ n) (p (σ n)) = c (σ n) from
      boundaryAffine_boundaryHoferPoint upper (c (σ n)) (hε (σ n))]
    exact hs.1
  have hPT : Tendsto (p ∘ σ) atTop (𝓝[HP] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hpL.comp hσ.tendsto_atTop,Eventually.of_forall fun n ↦ hp (σ n)⟩
  have hDL : ContinuousWithinAt (fderivWithin ℝ (e ∘ v) HP) HP p₀ :=
    ((contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn hv)).continuousOn_fderivWithin
      huDiff (by simp)) _ hp₀
  have hDlim := (HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hp₀ hder hDL).comp
    (tendsto_id.prodMk hPT)
  have hNorm : ‖fderivWithin ℝ (e ∘ v) HP p₀‖ = 1 :=
    tendsto_nhds_unique hDlim.norm (tendsto_const_nhds.congr' (hNorm₁.mono fun _ h ↦ h.symm))
  refine ⟨σ,v,hσ,hv,hEq,hTr,hNorm,(fun z _ ↦ hvK z),?_,?_,?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_filter]
    intro z hz
    apply ((tendstoLocallyUniformlyOn_iff_filter.1 hval) z hz).congr
    rw [eventually_prod_iff]
    let r := ‖z‖ + 1
    refine ⟨_,hσ.tendsto_atTop.eventually (hlocal r),
      (fun q : ℂ ↦ q ∈ HP ∩ ball 0 r),?_,?_⟩
    · exact inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one _))))
    · intro n hn q hq
      exact congrArg e (hAgree hn hq)
  · rw [tendstoLocallyUniformlyOn_iff_filter]
    intro z hz
    apply ((tendstoLocallyUniformlyOn_iff_filter.1 hder) z hz).congr
    rw [eventually_prod_iff]
    let r := ‖z‖ + 1
    refine ⟨_,hσ.tendsto_atTop.eventually (hlocal r), (fun q : ℂ ↦ q ∈ HP ∩ ball 0 r),?_,?_⟩
    · exact inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one _))))
    · intro n hn q hq
      exact (hWithin r n hn q hq).fderivWithin_eq ((hWithin r n hn q hq).eq_of_nhdsWithin hq.1)
  · intro q k
    have h := tendstoLocallyUniformlyOn_within_jets_congr_local
      (S := HP) (T := HP ∩ v ⁻¹' (extChartAt I q).source) inter_subset_left
      (f := fun n ↦ extChartAt I q ∘ u (σ n)) (g := fun n ↦ extChartAt I q ∘ raw (σ n)) (by
        intro z hz
        refine ⟨1,one_pos,?_⟩
        filter_upwards [hσ.tendsto_atTop.eventually (hlocal (‖z‖ + 1))] with n hn
        intro x hx
        have hx' : x ∈ ball 0 (‖z‖ + 1) := by
          rw [mem_ball_zero_iff]
          have hD : dist x z < 1 := hx.2
          have hh := dist_triangle x z 0
          rw [dist_zero_right,dist_zero_right] at hh
          linarith
        exact congrArg (extChartAt I q) (hAgree hn ⟨hx.1,hx'⟩)) (hJets q)
    simpa only [raw,a,Function.comp_assoc] using h k

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_smooth_halfPlane_graph_limit_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_smooth_halfPlane_graph_limit_of_normalized
