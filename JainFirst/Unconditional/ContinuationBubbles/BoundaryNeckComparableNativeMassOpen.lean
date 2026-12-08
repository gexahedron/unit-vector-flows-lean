module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassJets
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Native physical area on any compact trimmed test of the literal
signed comparable half-plane. The normalized graph may converge only
away from the collapsed finite points. The area readout is nevertheless
on the original native density and uses the fixed physical source of
the frozen limit, not the auxiliary tame form. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

variable {E H M Y F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ,R2) I)
local notation "TG" => TangentBundle IG (R2 × M)
local notation "HP" => boundaryHalfPlane
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

theorem tendsto_signed_comparable_native_density_on_compact_readback
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {P : N → R2 × M} (hP : ContMDiff I' IG ∞ P) {e : N → Y} (he : IsEmbedding e)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0)
    {u : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hu : ∀ n, ContMDiffOn IR I ∞ (u n) (closedStrip ∩ V n))
    (hEq : ∀ n q, q ∈ openStrip ∩ V n → LocalContinuationEquation D (u n) q)
    {m : ℕ → ℂ → ℝ} (hm : ∀ n, Integrable (m n))
    (hmEq : ∀ n z, z ∈ ball (0 : ℂ) 1 → boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      m n z = localContinuationDensity D (u n) (boundarySourceAffine upper s z))
    {c : ℕ → ℂ} (hc : ∀ n, (c n).im = 0) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {Z : Set ℂ} (hZ : Z.Finite) {W : ℕ → ℂ → N} {Γ : ℂ → N} :
    let S := HP \ Z
    let O (n : ℕ) := ball (0 : ℂ) 1 ∩ (boundarySourceAffine upper s) ⁻¹' V n
    (∀ n, ContMDiffOn IC I' ∞ (W n) (HP ∩ planeRescale (c n) (d n) ⁻¹' O n)) →
    (∀ n, EqOn (P ∘ W n) (G.symm ∘ fixedPhysicalGraph (u n) ∘
      boundarySourceAffine upper s ∘ planeRescale (c n) (d n))
      (HP ∩ planeRescale (c n) (d n) ⁻¹' O n)) →
    (∀ Q : Set ℂ, IsCompact Q → Q ⊆ S →
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) Q (O n)) →
    ContMDiffOn IC I' ∞ Γ HP →
    (∀ z ∈ HP, (G (P (Γ z))).1 = s) →
    (∀ z ∈ HP, mfderivWithin IC IG (P ∘ Γ) HP z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
        (P (Γ z)) (mfderivWithin IC IG (P ∘ Γ) HP z (1 : ℂ))) →
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ W n) (e ∘ Γ) atTop S →
    (∀ p, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt I' p ∘ W n) HP)
      (iteratedFDerivWithin ℝ 1 (extChartAt I' p ∘ Γ) HP) atTop
        (S ∩ Γ ⁻¹' (extChartAt I' p).source)) →
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ S →
      Tendsto (fun n ↦ ∫ z in Q,d n^2 * m n (planeRescale (c n) (d n) z)) atTop
        (𝓝 (∫ z in Q,boundaryAreaDensity form (Prod.snd ∘ G ∘ P ∘ Γ) HP z)) := by
  dsimp only
  let S := HP \ Z
  let B := boundarySourceAffine upper s
  let O (n : ℕ) := ball (0 : ℂ) 1 ∩ B ⁻¹' V n
  let a (n : ℕ) := planeRescale (c n) (d n)
  let Γg := P ∘ Γ
  let Pp := G ∘ P
  let w := fun z ↦ (G (Γg z)).2
  let Dens : TangentBundle I' N → ℝ := physicalGraphVerticalDensity D ∘ tangentMap I' IG Pp
  let b (n : ℕ) (z : ℂ) : ℝ := (d n)^2 * m n (a n z)
  intro hWsm hReadback hEx hΓ hBase hCR hVal hJets Q hQ hQS
  have hPp : ContMDiff I' IG ∞ Pp := G.contMDiff.comp hP
  have hZop := hZ.isClosed.isOpen_compl
  have hN (z : ℂ) (hz : z ∈ S) : Zᶜ ∈ 𝓝 z := hZop.mem_nhds hz.2
  have hHP : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hS : UniqueDiffOn ℝ S := by
    simpa only [S,Set.sdiff_eq] using hHP.inter hZop
  have hI (n : ℕ) (z : ℂ) : (a n z).im = d n*z.im := by
    simp only [a,planeRescale,add_im,Complex.smul_im,smul_eq_mul,hc,zero_add]
  have hDiff (x : ℂ) (hx : x ∈ S) :
      ∀ᶠ y : ℕ × ℂ in atTop ×ˢ 𝓝[S] x, MDifferentiableWithinAt IC I' (W y.1) S y.2 := by
    obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 (hN x hx)
    let T := HP ∩ closedBall x (r/2)
    have hT : IsCompact T := (isCompact_closedBall x (r/2)).of_isClosed_subset
      ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) inter_subset_right
    have hTS : T ⊆ S := fun z hz ↦
      ⟨hz.1,hrB (closedBall_subset_ball (half_lt_self hr) hz.2)⟩
    have hNear : S ∩ ball x (r/2) ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hr)))
    filter_upwards [(hEx T hT hTS).prod_mk hNear] with y hy
    have hyT : y.2 ∈ T := ⟨hy.2.1.1,ball_subset_closedBall hy.2.2⟩
    have hWT : MapsTo id T (HP ∩ a y.1 ⁻¹' O y.1) := fun z hz ↦ ⟨hz.1,hy.1 hz⟩
    have hM := ((hWsm y.1).mono hWT y.2 hyT).mdifferentiableWithinAt (by simp)
    refine hM.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy.2.2)))
      (fun z hz ↦ ⟨hz.1.1,ball_subset_closedBall hz.2⟩)
  have hJets' (p : N) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt I' p ∘ W n) S)
      (iteratedFDerivWithin ℝ 1 (extChartAt I' p ∘ Γ) S) atTop
        (S ∩ Γ ⁻¹' (extChartAt I' p).source) := by
    refine ((hJets p).congr (fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
    · simpa only [S,Set.sdiff_eq] using (iteratedFDerivWithin_inter (n := 1) (hN z hz.1)).symm
    · simpa only [S,Set.sdiff_eq] using (iteratedFDerivWithin_inter (n := 1) (hN z hz.1)).symm
  have hDens : Continuous Dens := (continuous_physicalGraphVerticalDensity D).comp
    (hPp.continuous_tangentMap (by simp))
  have hLV := footprint_density_locallyUniformlyOn_of_chart_jets hS
    ((hΓ.of_le (by simp)).mono sdiff_subset) hDiff he hVal hJets' hDens (1 : ℂ)
  have hCont : ContinuousOn (Dens ∘ footprintTangent (I := I') S Γ 1) S :=
    hDens.comp_continuousOn (footprintTangent_continuousOn hS
      ((hΓ.of_le (by simp)).mono sdiff_subset) 1)
  have hΓg : ContMDiffOn IC IG ∞ Γg HP := hP.comp_contMDiffOn hΓ
  have hArea (z : ℂ) (hz : z ∈ S) : Dens (footprintTangent (I := I' ) S Γ 1 z) =
      boundaryAreaDensity form w HP z := by
    have hvFrozen := (frozen_physical_equation_of_graph G hf D hHP.uniqueMDiffOn hΓg hBase hCR).2
    have hPcomp : mfderivWithin IC IG Γg HP z (1 : ℂ) =
        mfderiv I' IG P (Γ z) (mfderivWithin IC I' Γ HP z (1 : ℂ)) := by
      have h := mfderivWithin_comp z
        ((hP.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ))
        ((hΓ z hz.1).mdifferentiableWithinAt (by simp)) (mapsTo_univ _ _)
        (hHP z hz.1).uniqueMDiffWithinAt
      rw [mfderivWithin_univ] at h
      exact DFunLike.congr_fun h (1 : ℂ)
    have hGP (v : TangentSpace I' (Γ z)) : mfderiv I' IG Pp (Γ z) v =
        mfderiv IG IG G (Γg z) (mfderiv I' IG P (Γ z) v) :=
      DFunLike.congr_fun
        (mfderiv_comp (Γ z) (G.contMDiff.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))) v
    change physicalGraphVerticalDensity D
      (⟨Pp (Γ z),mfderiv I' IG Pp (Γ z) (mfderivWithin IC I' Γ S z (1 : ℂ))⟩ : TG) = _
    rw [show mfderivWithin IC I' Γ S z = mfderivWithin IC I' Γ HP z by
      simp only [S,Set.sdiff_eq,mfderivWithin_inter (hN z hz)],hGP,← hPcomp]
    rw [physicalGraphVerticalDensity_eq,
      frozen_graph_mfderivWithin_push G hHP.uniqueMDiffOn hΓg hBase hz.1 (1 : ℂ),boundaryAreaDensity]
    change _ = form.eval₂ (w z) (mfderivWithin IC I w HP z (1 : ℂ))
      (mfderivWithin IC I w HP z Complex.I)
    rw [show mfderivWithin IC I w HP z Complex.I = _ from hvFrozen z hz.1]
    change form.eval₂ (w z) _ (D.complexStructure.tangentEndomorphism (G (Γg z)) _) =
      form.eval₂ (w z) _ ((D.complexStructure.freezeSmooth s).toEndomorphism (w z) _)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
      show G (Γg z) = (s,w z) from Prod.ext (hBase z hz.1) rfl]
    exact congrArg (fun a ↦ form.eval₂ (w z) (mfderivWithin IC I w HP z (1 : ℂ)) a)
      (D.complexStructure.tangentEndomorphism_apply (s,w z) (mfderivWithin IC I w HP z (1 : ℂ)))
  have hRead (n : ℕ) (z : ℂ) (hz : z ∈ S) (hi : 0 < z.im) (hO : a n z ∈ O n) :
      Dens (footprintTangent (I := I') S (W n) 1 z) = b n z := by
    have hIn : B (a n z) ∈ openStrip ∩ V n :=
      ⟨boundarySourceAffine_mem_openStrip upper hs le_rfl hO.1
        (by rw [hI]; exact mul_pos (hd n) hi),hO.2⟩
    have hOp : IsOpen (openStrip ∩ V n) := (isOpen_Ioo.preimage continuous_snd).inter (hV n)
    have hfD : MDifferentiableAt IR I (u n) (B (a n z)) :=
      (((hu n).mono (fun _ (h : _ ∈ openStrip ∩ V n) ↦ ⟨Ioo_subset_Icc_self h.1,h.2⟩)).contMDiffAt
        (hOp.mem_nhds hIn)).mdifferentiableAt (by simp)
    have hPnear : HP ∈ 𝓝 z := mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi) (fun _ (h : 0 < _) ↦ h.le)
    have hOopen : IsOpen (O n) := isOpen_ball.inter
      ((hV n).preimage (boundarySourceAffine_smooth upper s).continuous)
    have haCont : Continuous (a n) := by
      change Continuous (fun x : ℂ ↦ c n + d n • x)
      fun_prop
    have hSrc : HP ∩ a n ⁻¹' O n ∈ 𝓝 z :=
      inter_mem hPnear ((hOopen.preimage haCont).mem_nhds hO)
    have hW : MDifferentiableAt IC I' (W n) z :=
      ((hWsm n).contMDiffAt hSrc).mdifferentiableAt (by simp)
    have hSnear : S ∈ 𝓝 z := by
      rw [show S = HP ∩ Zᶜ from (Set.sdiff_eq ..).symm]
      exact inter_mem (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi)
        (fun _ (h : 0 < _) ↦ h.le)) (hN z hz)
    let aa := planeRescale (LInv (B (c n))) (if upper then -d n else d n)
    have hArg (x : ℂ) : B (a n x) = L (aa x) :=
      congrFun (boundarySourceAffine_comp_planeRescale upper s (c n) (d n)) x
    have hExact : Pp ∘ W n =ᶠ[𝓝 z] (fixedPhysicalGraph (u n) ∘ L) ∘ aa := by
      filter_upwards [hSrc] with x hx
      have hr := congrArg G (hReadback n hx)
      change G (P (W n x)) = G (G.symm (B (a n x),u n (B (a n x)))) at hr
      rw [G.apply_symm_apply,hArg] at hr
      exact hr
    have hComp : mfderiv IC IG (Pp ∘ W n) z (1 : ℂ) =
        mfderiv I' IG Pp (W n z) (mfderiv IC I' (W n) z (1 : ℂ)) :=
      DFunLike.congr_fun (mfderiv_comp z (hPp.mdifferentiableAt (by simp)) hW) (1 : ℂ)
    change physicalGraphVerticalDensity D
      (⟨Pp (W n z),mfderiv I' IG Pp (W n z) (mfderivWithin IC I' (W n) S z (1 : ℂ))⟩ : TG) = _
    rw [mfderivWithin_of_mem_nhds hSnear,← hComp,
      show Pp (W n z) = (Pp ∘ W n) z from rfl,hExact.eq_of_nhds,hExact.mfderiv_eq]
    have hEval := physicalGraphVerticalDensity_planeRescale
      (show MDifferentiableAt IR I (u n) (L (aa z)) from hArg z ▸ hfD)
      (show LocalContinuationEquation D (u n) (L (aa z)) from hArg z ▸ hEq n _ hIn)
    have hSq : (if upper then -d n else d n)^2 = (d n)^2 := by cases upper <;> simp
    change physicalGraphVerticalDensity D _ =
      (if upper then -d n else d n)^2 * localContinuationDensity D (u n) (L (aa z)) at hEval
    rw [hSq,← hArg z] at hEval
    exact hEval.trans (congrArg (fun x ↦ (d n)^2*x) (hmEq n (a n z) hO.1 hIn).symm)

  obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn (hCont.mono hQS)
  have huQ := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).1 (hLV.mono hQS)
  have hNorm : ∀ᶠ n in atTop, ∀ z ∈ Q, ‖Dens (footprintTangent (I := I') S (W n) 1 z)‖ ≤ C+1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 huQ 1 one_pos] with n hn z hz
    have hh := hn z hz
    rw [dist_comm,dist_eq_norm] at hh
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hC z hz) hh.le)
  have hAE : ∀ᵐ z ∂volume.restrict Q, z ∈ Q ∧ 0 < z.im := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_mono Measure.restrict_le_self Complex.ae_im_ne_zero] with z hz hi
    exact ⟨hz,lt_of_le_of_ne (hQS hz).1 hi.symm⟩
  have hBound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict Q, ‖b n z‖ ≤ C+1 := by
    filter_upwards [hEx Q hQ hQS,hNorm] with n hn hb
    exact hAE.mono fun z hz ↦ (hRead n z (hQS hz.1) hz.2 (hn hz.1)) ▸ hb z hz.1
  have hLim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun n ↦ b n z) atTop
      (𝓝 (boundaryAreaDensity form w HP z)) := by
    filter_upwards [hAE] with z hz
    have ht := hLV.tendsto_at (hQS hz.1)
    rw [Function.comp_apply,hArea z (hQS hz.1)] at ht
    exact ht.congr' ((hEx Q hQ hQS).mono fun n hn ↦ hRead n z (hQS hz.1) hz.2 (hn hz.1))
  have hMeas (n : ℕ) : AEStronglyMeasurable (b n) (volume.restrict Q) :=
    ((aemeasurable_const.mul ((hm n).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_add_smul volume (c n) (hd n).ne'))).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  exact tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hMeas) ⟨C+1,hBound⟩ hLim

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_signed_comparable_native_density_on_compact_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_signed_comparable_native_density_on_compact_readback
