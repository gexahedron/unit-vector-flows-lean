module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingHalfPlaneLimit
public import JainFirst.Unconditional.ContinuationBubbles.RescalingReadback
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLift
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.StripCompactnessRescaling

/-! A moving continuation graph need only be tame near its retained compact
image. The original all-jets convergence is read back from that open
subtype, with exactly the physical graph boundary label and normalization. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 450000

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

theorem exists_open_tame_halfPlane_graph_limit_of_normalized
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
    {j : N → M} (hL : hΩ.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
    (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
    (hTame : ∀ x ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ x v (J x v))
    (upper : Bool) {w : ℕ → ℂ → M} {z₀ : ℂ}
    (hw : ∀ n, ContMDiffOn Ic I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {q : ℂ | q.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv Ic I (w n) z Complex.I = J (w n z) (mfderiv Ic I (w n) z (1 : ℂ)))
    (hTrace : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 →
      z.im = (if upper then 1 else 0) → w n z ∈ range j)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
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
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ w (σ n) ∘ boundaryAffine upper (c (σ n)).re (ε (σ n))) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) HP) atTop
        (HP ∩ v ⁻¹' (extChartAt I p).source) := by
  classical
  let S := complexStrip ∩ ball z₀ 1
  let val : U → M := Subtype.val
  let lift (n : ℕ) (z : ℂ) : U := if h : w n z ∈ U then ⟨w n z,h⟩ else base
  have hVal (n : ℕ) : EqOn (val ∘ lift n) (w n) S := by
    intro z hz
    have hh : w n z ∈ U := hKU (hConf n hz)
    change ↑(if h : w n z ∈ U then (⟨w n z,h⟩ : U) else base) = w n z
    rw [dite_eq_left hh]
  have hLift (n : ℕ) : ContMDiffOn Ic I ∞ (lift n) S :=
    (ContMDiffOn.subtypeVal_comp_iff U _ S).mp ((hw n).congr (fun z hz ↦ hVal n hz))
  let JU := restrictGraphStructure J U
  let ΩU : SmoothTwoForm I U := SmoothForm.mpullback val contMDiff_subtype_val Ω
  have hΩU : ΩU.IsNondegenerate := hΩ.mpullback_subtype_val U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U hTame
  let jU := openGraphLabel U hL.isImmersion.contMDiff.continuous
  have hjU : hΩU.IsLagrangianEmbedding I' jU := openGraphLabel_isLagrangian U hΩ hL
  have hcU : IsClosed (range jU) := openGraphLabel_closed U hL.isImmersion.contMDiff.continuous hC
  have hjRange : range jU = val ⁻¹' range j := openGraphLabel_range ..
  have hTr (n : ℕ) (z : ℂ) (hz : z ∈ S) (ht : z.im = if upper then 1 else 0) :
      lift n z ∈ range jU := by
    rw [hjRange]
    change (val ∘ lift n) z ∈ range j
    rw [hVal n hz]
    exact hTrace n z hz ht
  let KU := val ⁻¹' K
  have hKUE : val '' KU = K := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hKU hx⟩,hx,rfl⟩
  have hCKU : IsCompact KU :=
    U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2 (hKUE ▸ hK)
  have hLiftK (n : ℕ) : MapsTo (lift n) S KU := by
    intro z hz
    change (val ∘ lift n) z ∈ K
    rw [hVal n hz]
    exact hConf n hz
  have hValNear (n : ℕ) {z : ℂ}
      (hz : z ∈ {q : ℂ | q.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1) :
      val ∘ lift n =ᶠ[𝓝 z] w n := by
    have hO : IsOpen ({q : ℂ | q.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1) :=
      (isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball
    filter_upwards [hO.mem_nhds hz] with q hq
    exact hVal n ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
  have hCRU (n : ℕ) (z : ℂ)
      (hz : z ∈ {q : ℂ | q.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1) :
      mfderiv Ic I (lift n) z Complex.I = JU (lift n z) (mfderiv Ic I (lift n) z (1 : ℂ)) := by
    let L := Manifold.tangentSpaceOpenEquiv (I := I) (lift n z)
    have hh := hValNear n hz
    have hD (d : ℂ) : L (mfderiv Ic I (lift n) z d) = mfderiv Ic I (w n) z d := by
      have h := DFunLike.congr_fun (hh.mfderiv_eq (I := Ic) (I' := I)) d
      erw [Manifold.mfderiv_subtype_val_comp_apply] at h
      change mfderiv Ic I (lift n) z d = mfderiv Ic I (w n) z d at h
      change L (mfderiv Ic I (lift n) z d) = _
      erw [Manifold.tangentSpaceOpenEquiv_apply]
      exact h
    apply L.injective
    have hre : JU (lift n z) (mfderiv Ic I (lift n) z (1 : ℂ)) =
        L.symm (J (val (lift n z)) (L (mfderiv Ic I (lift n) z (1 : ℂ)))) := by
      rw [show JU = restrictGraphStructure J U from rfl,restrictGraphStructure,
        ContMDiffAlmostComplexStructure.toSmooth_apply,ContMDiffAlmostComplexStructure.restrictOpen_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply]
    erw [hre,ContinuousLinearEquiv.apply_symm_apply,hD,hD]
    exact hh.eq_of_nhds.symm ▸ hCR n z hz
  let eU : U → W := e ∘ val
  have heU : Isometry eU := he.comp isometry_subtype_coe
  have heU' : IsImmersion I 𝓘(ℝ,W) ∞ eU :=
    isImmersion_comp_isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (U := U)) he'
  have hNorm (n : ℕ) {y : ℂ} (hy : y ∈ S) :
      fderivWithin ℝ (eU ∘ lift n) complexStrip y =
        fderivWithin ℝ (e ∘ w n) complexStrip y := by
    have hEq : eU ∘ lift n =ᶠ[𝓝[complexStrip] y] e ∘ w n := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy.2)] with z hz hz'
      exact congrArg e (hVal n ⟨hz,hz'⟩)
    exact hEq.fderivWithin_eq (hEq.eq_of_nhdsWithin hy.1)
  have hScaleU : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (eU ∘ lift n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (eU ∘ lift n) complexStrip y‖ ≤ 2 := by
    filter_upwards [hScale,hc.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)),
      hShrink.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hcn hsn
    have hc' : c n ∈ S := ⟨hcS n,ball_subset_ball (by norm_num) hcn⟩
    refine ⟨by rw [hNorm n hc']; exact hn.1,?_⟩
    intro y hy hd
    have hb : y ∈ ball z₀ 1 := by
      have h := dist_triangle y (c n) z₀
      rw [dist_comm y (c n)] at h
      change dist y z₀ < 1
      linarith [mem_ball.1 hcn]
    rw [hNorm n ⟨hy,hb⟩]
    exact hn.2 y hy hd
  obtain ⟨σ,v,hσ,hv,hEq,hvTr,hvN,hvK,hvals,_,hjets⟩ :=
    exists_smooth_halfPlane_graph_limit_of_normalized heU.isEmbedding heU' hjU hcU JU hJU
      upper hLift hCRU hTr hCKU hLiftK hcS hc hε hε₀ hR hShrink hb hGap hScaleU
  let a (n : ℕ) := boundaryAffine upper (c (σ n)).re (ε (σ n))
  have hA (n : ℕ) : ContDiff ℝ ∞ (a n) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ ((c (σ n)).re : ℂ) + (ε (σ n) : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ ((c (σ n)).re : ℂ) + Complex.I - (ε (σ n) : ℂ) * z)
      fun_prop
  have hlocal (r : ℝ) : ∀ᶠ n in atTop, MapsTo (a n) (HP ∩ closedBall 0 r) S := by
    filter_upwards [hσ.tendsto_atTop.eventually (boundaryAffine_hofer_windows upper hcS hε hε₀ hR hGap r),
      hσ.tendsto_atTop.eventually (hc.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))),
      hσ.tendsto_atTop.eventually (hShrink.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))]
      with n hn hcn hsn z hz
    obtain ⟨hS,hD⟩ := hn z hz
    refine ⟨hS,?_⟩
    have h := dist_triangle (a n z) (c (σ n)) z₀
    rw [dist_comm (a n z) (c (σ n))] at h
    change dist (a n z) z₀ < 1
    linarith [mem_ball.1 hcn]
  have hNear (z : ℂ) (hz : z ∈ HP) : ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      MapsTo (a n) (HP ∩ ball z r) S := by
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hlocal (‖z‖ + 1)] with n hn y hy
    apply hn (show y ∈ HP ∩ closedBall (0 : ℂ) (‖z‖ + 1) from ⟨hy.1,?_⟩)
    have h := dist_triangle y z 0
    rw [dist_zero_right,dist_zero_right] at h
    exact mem_closedBall_zero_iff.2 (by linarith [mem_ball.1 hy.2])
  have hSm (z : ℂ) (hz : z ∈ HP) : ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ContMDiffOn Ic I ∞ (lift (σ n) ∘ a n) (HP ∩ ball z r) := by
    obtain ⟨r,hr,hmap⟩ := hNear z hz
    exact ⟨r,hr,hmap.mono fun n hn ↦ (hLift (σ n)).comp (hA n).contMDiff.contMDiffOn hn⟩
  have hSmooth : ContMDiffOn Ic I ∞ (val ∘ v) HP := contMDiff_subtype_val.comp_contMDiffOn hv
  have hUnique : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hConvex : Convex ℝ HP := convex_halfSpace_im_ge 0
  have hClosed : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hThick : HP ⊆ closure (interior HP) := by
    simpa only [boundaryHalfPlane,univ_inter] using
      subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  have hOut (z : ℂ) (hz : z ∈ HP) :
      mfderivWithin Ic I (val ∘ v) HP z Complex.I =
        J (val (v z)) (mfderivWithin Ic I (val ∘ v) HP z (1 : ℂ)) := by
    let L := Manifold.tangentSpaceOpenEquiv (I := I) (v z)
    have hder (d : ℂ) : mfderivWithin Ic I (val ∘ v) HP z d =
        L (mfderivWithin Ic I v HP z d) := by
      have hG : MDifferentiableWithinAt I I val (univ : Set U) (v z) :=
        ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      have h := mfderivWithin_comp z hG (hv.mdifferentiableOn (by simp) _ hz)
        (fun y _ ↦ (mem_univ (v y))) (hUnique z hz).uniqueMDiffWithinAt
      rw [mfderivWithin_univ,Manifold.mfderiv_subtype_val] at h
      exact DFunLike.congr_fun h d
    rw [hder,hder,hEq z hz]
    have hre : JU (v z) (mfderivWithin Ic I v HP z (1 : ℂ)) =
        L.symm (J (val (v z)) (L (mfderivWithin Ic I v HP z (1 : ℂ)))) := by
      rw [show JU = restrictGraphStructure J U from rfl,restrictGraphStructure,
        ContMDiffAlmostComplexStructure.toSmooth_apply,ContMDiffAlmostComplexStructure.restrictOpen_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply]
    rw [hre,ContinuousLinearEquiv.apply_symm_apply]
  have hV : TendstoLocallyUniformlyOn (fun n ↦ lift (σ n) ∘ a n) v atTop HP :=
    graph_values_of_isometric_readout heU hvals
  refine ⟨σ,val ∘ v,hσ,hSmooth,hOut,?_,hvN,hvK,?_,?_⟩
  · intro z hz
    have h := hvTr z hz
    rwa [hjRange] at h
  · rw [tendstoLocallyUniformlyOn_iff_filter]
    intro z hz
    apply ((tendstoLocallyUniformlyOn_iff_filter.1 hvals) z hz).congr
    obtain ⟨r,hr,hm⟩ := hNear z hz
    rw [eventually_prod_iff]
    refine ⟨_,hm,(fun q : ℂ ↦ q ∈ HP ∩ ball z r),?_,?_⟩
    · exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hr))
    · intro n hn q hq
      exact congrArg e (hVal (σ n) (hn hq))
  · intro p k
    have hh := rescaled_graph_jets_readback contMDiff_subtype_val hClosed hConvex hUnique hThick
      hSm hv hV hjets p
    have hh' := tendstoLocallyUniformlyOn_within_jets_congr_local inter_subset_left
      (S := HP) (f := fun n ↦ extChartAt I p ∘ val ∘ (lift (σ n) ∘ a n))
      (g := fun n ↦ extChartAt I p ∘ w (σ n) ∘ a n) (by
        intro z hz
        obtain ⟨r,hr,hm⟩ := hNear z hz.1
        refine ⟨r,hr,hm.mono fun n hn q hq ↦ ?_⟩
        exact congrArg (extChartAt I p) (hVal (σ n) (hn hq))) hh
    simpa only [a,Function.comp_assoc] using hh' k

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_open_tame_halfPlane_graph_limit_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_open_tame_halfPlane_graph_limit_of_normalized
