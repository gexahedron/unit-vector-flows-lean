module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualDisc
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedOuterWindows
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualAffine
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeMassOpen
public import JainFirst.Unconditional.ContinuationBubbles.NativeSignedTrimmedArea
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualGeometry
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedGapFootprint
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalComparable
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutGeometry
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint
import all JainFirst.StripBubble2Separation

/-! Actual original charge extraction on the signed outer mixed cylindrical gap, preserving the moving gauge and every native physical affine jet. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 280000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section General

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Ω : SmoothTwoForm I M}

local notation "IR" => 𝓘(ℝ,R2)
local notation "Ig" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- Original native charge on a clean comparable edge test yields a
smaller positively charged original probe or an exact comparable
terminal. The graph-density cutoff is only an analytic comparison;
the smaller charge and accepted terminal footprints use the original
continuation density and the same selected moving gauge. -/
theorem selected_boundary_comparable_actual_disc_or_smaller_charge
    (hΩ : Ω.IsSymplectic) {e : R2 × M → W}
    (he : IsSmoothEmbedding Ig 𝓘(ℝ,W) ∞ e)
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set M} {i o : C(ChordInterval,M)}
    (u : ℕ → ContinuationStrip D lower upper i o) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (D' : ContinuationData Ω) (gauge : Gauge) (top : Bool)
    {p : R2} (hp : p.2 = if top then 1 else 0)
    {K lo hi : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hΩ.isNondegenerate D' gauge u σ s (closedBall p 1) K)
    (hFirst : ∀ X : R2 × M, (gauge X).1 = X.1)
    {F' H' N' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
    [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
    {j₀ : N' → M} (hLag : (hΩ.isNondegenerate).IsLagrangianEmbedding I' j₀) (hClosed : IsClosed (range j₀))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall p 1, z.2 = p.2 →
      (gauge.symm (z,selectedBubbleWindowMap u σ s n z)).2 ∈ range j₀)
    (hFinish : SelectedDiscClosure hΩ.isNondegenerate D' gauge (L (LInv p)) K top (range j₀) (if top then hi else lo))
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B)
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ HP)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQF : Q ⊆ HP \ (F : Set ℂ))
    {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in aff (c n) (d n) '' Q,
      selectedShiftedBubbleDensity u σ s n (LInv (boundarySourceAffine top p z))) :
    let A := boundarySourceAffine top p
    let P := HP \ (F : Set ℂ)
    (∃ δ' > 0, ∃ (κ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono κ ∧ q ∈ P ∧ (∀ n, y n ∈ P) ∧ Tendsto y atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let Q := originalNeckProbeFootprint A (s (κ n))
          (aff (c (κ n)) (d (κ n)) '' (HP ∩ closedBall (y n) (r n/2)))
        Q ⊆ Floer.closedStrip ∧ δ' ≤ ∫ z in Q, continuationDensity D (u ((σ ∘ κ) n)).map z) ∨
    (∃ (κ : ℕ → ℕ), StrictMono κ ∧ ∃ (C : NativeTrimmedPayloadChart u (σ ∘ κ) D' p lo hi K),
      C.center = (fun n ↦ (s (κ n):ℂ) + LInv (A (c (κ n)))) ∧
      C.scale = (fun n ↦ if top then -d (κ n) else d (κ n)) ∧ C.domain = HP ∧ C.exceptional = F ∧
      NativeAffineSourceFence C.center C.scale C.domain ∧
      Nonempty (NativePhysicalChartShape C.center C.scale C.domain) ∧
      NativePhysicalAffineMapReadback u (σ ∘ κ) C.center C.scale C.map C.domain C.exceptional ∧
      NativeAffineRootAnchor (s ∘ κ) C.center C.scale p) := by
  classical
  let w := selectedBubbleWindowMap u σ s
  let Bsrc := boundarySourceAffine top p
  let A := closedBall p 1
  let S₀ := gauge.symm '' (A ×ˢ K)
  let J := SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hΩ.isNondegenerate D')
  let Z : Set ℂ := F
  obtain ⟨V,hV,hVA,hW,hWK,hEq,hNative,hTraceV,hEx,hMInt,hNativeAE⟩ :=
    exists_selected_gauged_signed_comparable_windows hΩ.isNondegenerate D' gauge u σ s top hp hConf hData hTrace hc hd hd₀
  let O (n : ℕ) := ball (0 : ℂ) 1 ∩ Bsrc ⁻¹' V n
  have hO1 (n : ℕ) : O n ⊆ {z | z.im < 1} := fun z hz ↦
    (le_abs_self z.im).trans_lt ((Complex.abs_im_le_norm z).trans_lt (by
      simpa only [mem_ball,dist_zero_right] using hz.1))
  have hA : IsCompact A := isCompact_closedBall _ _
  have hS₀ : IsCompact S₀ := hData.graph_compact
  obtain ⟨C,hC,U,hKU,hTame⟩ := hData.tame_neighborhood
  let ω₀ := graphPlaneForm C hC.ne'
  let formG := ω₀.prod Ω
  have hΩG : formG.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  let ΩU : SmoothTwoForm Ig U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val formG
  let JU := restrictGraphStructure J U
  have hTU : (U : Set (R2 × M)) ⊆ graphTameLocus formG J := hTame
  let j := Prod.map (graphBoundaryLine p.2) j₀
  have hj : hΩG.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') j :=
    graphProductLabel_isLagrangian C hC.ne' p.2 hΩ.isNondegenerate hLag
  have hcj : IsClosed (range j) := graphProductLabel_closed p.2 hClosed
  have hrj : range j = {q : R2 | q.2 = p.2} ×ˢ range j₀ := graphProductLabel_range p.2 j₀
  let jU := openGraphLabel U hj.isImmersion.contMDiff.continuous
  let eU := e ∘ (Subtype.val : U → R2 × M)
  have heU : IsSmoothEmbedding Ig 𝓘(ℝ,W) ∞ eU := he.comp_subtypeVal U
  let KU : Set U := Subtype.val ⁻¹' S₀
  have hKUC : IsCompact KU := by
    have hImg : (Subtype.val : U → R2 × M) '' KU = S₀ := by
      ext t
      constructor
      · rintro ⟨z,hz,rfl⟩; exact hz
      · intro hz; exact ⟨⟨t,hKU hz⟩,hz,rfl⟩
    exact IsEmbedding.subtypeVal.isCompact_iff.2 (hImg ▸ hS₀)
  have hpS : p ∈ Floer.closedStrip := by
    change p.2 ∈ Icc (0:ℝ) 1
    rw [hp]
    cases top <;> norm_num
  let base : U := ⟨gauge.symm (p,w 0 p),hKU
    (mem_image_of_mem _ ⟨mem_closedBall_self zero_le_one,hConf 0 hpS⟩)⟩
  let f (n : ℕ) := (fun z ↦ gauge.symm (z,w n z)) ∘ Bsrc
  let m (n : ℕ) (z : ℂ) := selectedShiftedBubbleDensity u σ s n (LInv (Bsrc z))
  have hSMap (n : ℕ) : MapsTo Bsrc (HP ∩ O n) (Floer.closedStrip ∩ V n) := fun z hz ↦
    ⟨boundarySourceAffine_mem_strip top hp le_rfl ⟨hz.1,hz.2.1⟩,hz.2.2⟩
  have hMB : ∀ᶠ n in atTop, (∫ z in HP ∩ O n, m n z) ≤ B := by
    filter_upwards [hB] with n hn
    let F : ℂ → ℂ := Complex.measurableEquivRealProd.symm ∘ Bsrc
    have hF : MeasurePreserving F := Complex.volume_preserving_equiv_real_prod.symm.comp
      (measurePreserving_boundarySourceAffine top p)
    have hFe : MeasurableEmbedding F := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine top p)
    change (∫ z in HP ∩ O n, selectedShiftedBubbleDensity u σ s n (F z)) ≤ B
    rw [← hF.setIntegral_image_emb hFe]
    exact ((selected_shifted_bubble_density_control u σ s n).2.2 (F '' (HP ∩ O n))).trans hn
  let g (n : ℕ) := (HP ∩ O n).indicator (boundaryAreaDensity formG (f n) HP)
  obtain ⟨Cg,hCg,Cb,hCb,hCut⟩ := exists_signed_native_gauged_comparable_cutoff
    hΩ.isNondegenerate D' gauge formG U hTU hA hK hKU top hp
  have hCut' (n : ℕ) := hCut (v := w n) (V := V n) (hV n) (hVA n) (hW n) (hWK n) (hEq n)
    ((hMInt n).integrableOn.congr (hNativeAE n))
  have hLift (n : ℕ) : ∃ W : ℂ → U, ContMDiffOn IC Ig ∞ W (HP ∩ O n) ∧
      EqOn (Subtype.val ∘ W) (f n) (HP ∩ O n) ∧
      (∀ z ∈ HP ∩ O n, mfderivWithin IC Ig W HP z Complex.I =
        JU (W z) (mfderivWithin IC Ig W HP z (1 : ℂ))) ∧
      (∀ z ∈ O n, 0 < z.im → boundaryAreaDensity ΩU W HP z = boundaryAreaDensity formG (f n) HP z) := by
    obtain ⟨hO,hF,hFU,hCR,_,_,_,_,_⟩ := hCut' n
    apply exists_open_boundary_graph_window_lift (form := formG) U base hO (hO1 n) hF
    · exact fun z hz ↦ hKU (hFU hz)
    · intro z hz hI
      have h := hCR z ⟨hI.le,hz⟩
      have hn : HP ∈ 𝓝 z := mem_of_superset
        ((isOpen_lt continuous_const continuous_im).mem_nhds hI) (fun r hr ↦ (show 0 < r.im from hr).le)
      simpa only [mfderivWithin_of_mem_nhds hn] using h
  choose W hWS hRead hCR hGArea using hLift
  let a (n : ℕ) := (HP ∩ O n).indicator (boundaryAreaDensity ΩU (W n) HP)
  have hCutAE (n : ℕ) : a n =ᵐ[volume] g n := by
    filter_upwards [Complex.ae_im_ne_zero] with z hz
    by_cases h : z ∈ HP ∩ O n
    · exact (indicator_of_mem h _).trans ((hGArea n z h.2 (lt_of_le_of_ne h.1 hz.symm)).trans
        (indicator_of_mem h _).symm)
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem h _).symm
  have ha (n : ℕ) : Integrable (a n) := (hCut' n).2.2.2.2.2.1.congr (hCutAE n).symm
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U hTU
  have ha₀ (n : ℕ) (z : ℂ) : 0 ≤ a n z := by
    by_cases hz : z ∈ HP ∩ O n
    · rw [show a n z = boundaryAreaDensity ΩU (W n) HP z from indicator_of_mem hz _]
      exact boundary_neck_area_nonneg hJU (hCR n z hz)
    · rw [show a n z = 0 from indicator_of_notMem hz _]
  have hAV (n : ℕ) : volume.real (HP ∩ O n) ≤ volume.real (ball (0 : ℂ) 1) :=
    measureReal_mono (fun _ hz ↦ hz.2.1) measure_ball_lt_top.ne
  have haB : ∀ᶠ n in atTop, ∫ z,a n z ≤ Cg*(volume.real (ball (0 : ℂ) 1)+B) := by
    filter_upwards [hMB] with n hn
    have hUpp := (hCut' n).2.2.2.2.2.2.2.1
    have hEq := integral_congr_ae (hNativeAE n)
    rw [integral_congr_ae (hCutAE n)]
    exact hUpp.trans (mul_le_mul_of_nonneg_left (add_le_add (hAV n) (hEq.symm ▸ hn)) hCg.le)
  have hHP : MeasurableSet HP := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hCmp (n : ℕ) (Q : Set ℂ) (hQ : MeasurableSet Q) (hQS : Q ⊆ HP ∩ O n) :
      (volume.real Q + ∫ z in Q,m n z) ≤ Cb*(∫ z in Q,a n z) ∧
      (∫ z in Q,a n z) ≤ Cg*(volume.real Q + ∫ z in Q,m n z) := by
    have hn := (hCut' n).2.2.2.2.2.2.2.2 Q hQ hQS
    have hEq := integral_congr_ae ((hNativeAE n).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hQS)))
    have hEq' := integral_congr_ae (ae_restrict_of_ae (hCutAE n) : a n =ᵐ[volume.restrict Q] g n)
    change (∫ z in Q,m n z) = ∫ z in Q,localContinuationDensity D' (w n) (Bsrc z) at hEq
    change (volume.real Q + ∫ z in Q,localContinuationDensity D' (w n) (Bsrc z)) ≤ Cb*(∫ z in Q,g n z) ∧
      (∫ z in Q,g n z) ≤ Cg*(volume.real Q + ∫ z in Q,localContinuationDensity D' (w n) (Bsrc z)) at hn
    rw [← hEq,← hEq'] at hn
    exact hn
  have hGraphMass : ∀ᶠ n in atTop, δ/Cb ≤ ∫ z in aff (c n) (d n) '' Q,a n z := by
    filter_upwards [hEx Q hQ,hCharge] with n hn hm
    have hSS : aff (c n) (d n) '' Q ⊆ HP ∩ O n := by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨?_,hn hz⟩
      change 0 ≤ (aff (c n) (d n) z).im
      simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,
        Complex.smul_im,smul_eq_mul] using mul_nonneg (hd n).le (hQF hz).1
    have hAQ : IsCompact (aff (c n) (d n) '' Q) := hQ.image (by
      change Continuous (fun z : ℂ ↦ c n + d n • z)
      fun_prop)
    exact (div_le_iff₀ hCb).2 (by
      have hh := (hCmp n _ hAQ.measurableSet hSS).1
      change δ ≤ ∫ z in aff (c n) (d n) '' Q,m n z at hm
      have hM := hm.trans (le_add_of_nonneg_left
        (measureReal_nonneg (μ := volume) (s := aff (c n) (d n) '' Q)))
      simpa only [mul_comm Cb] using hM.trans hh)
  have hjUR := openGraphLabel_range U hj.isImmersion.contMDiff.continuous
  have hTraceW (n : ℕ) (z : ℂ) (hz : z ∈ O n) (hI : z.im = 0) : W n z ∈ range jU := by
    rw [hjUR]
    change (W n z : R2 × M) ∈ range j
    rw [show (W n z : R2 × M) = f n z from hRead n ⟨hI.ge,hz⟩,hrj]
    have h := boundarySourceAffine_trace top p hI
    have hpG : (gauge.symm (Bsrc z,w n (Bsrc z))).1 = Bsrc z :=
      (hFirst _).symm.trans (congrArg Prod.fst (gauge.apply_symm_apply _))
    exact ⟨(congrArg Prod.snd hpG).trans h,hTraceV n _ hz.2 h⟩
  have hCW (n : ℕ) : MapsTo (W n) (HP ∩ O n) KU := by
    intro z hz
    change (W n z : R2 × M) ∈ S₀
    rw [show (W n z : R2 × M) = f n z from hRead n hz]
    exact mem_image_of_mem _ ⟨hVA n (hSMap n hz).2,hWK n (hSMap n hz)⟩
  have hAlt := comparable_boundary_affine_fixed_window_extracts_smaller_or_disc
    (hΩG.mpullback_subtype_val U) hJU (openGraphLabel_isLagrangian U hΩG.isNondegenerate hj)
    (openGraphLabel_closed U hj.isImmersion.contMDiff.continuous hcj) heU hKUC
    (show Z.Finite from F.finite_toSet) hF
    (fun n ↦ (hCut' n).1) hWS hCW hCR hTraceW hcR hd
    (fun T hT _ ↦ hEx T hT) ha ha₀ haB
    (fun n z hz ↦ indicator_of_mem hz _) hQ hQF (div_pos hδ hCb)
    (by simpa only [StripCompactness.affineFootprint,StableExtraction.planeRescale,Complex.real_smul] using hGraphMass)
  rcases hAlt with hSmall | hDisc
  · obtain ⟨δ',hδ',κ,q,y,r,hκ,hq,hy,hY,hr,hr₀,hMass⟩ := hSmall
    left
    refine ⟨δ'/(2*Cg),div_pos hδ' (by positivity),κ,q,y,r,hκ,hq,hy,hY,hr,hr₀,?_⟩
    let Q (n : ℕ) := aff (c (κ n)) (d (κ n)) '' (HP ∩ closedBall (y n) (r n/2))
    have hQHP (n : ℕ) : Q n ⊆ HP := by
      rintro _ ⟨z,hz,rfl⟩
      change 0 ≤ (aff (c (κ n)) (d (κ n)) z).im
      simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,
        Complex.smul_im,smul_eq_mul] using mul_nonneg (hd (κ n)).le hz.1
    have hComp (n : ℕ) : IsCompact (Q n) := by
      have hB : IsCompact (HP ∩ closedBall (y n) (r n/2)) :=
        (isCompact_closedBall _ _).of_isClosed_subset
          ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) inter_subset_right
      exact hB.image (by
        change Continuous (fun z : ℂ ↦ c (κ n) + d (κ n) • z)
        fun_prop)
    have hBall (n : ℕ) : Q n ⊆ closedBall (aff (c (κ n)) (d (κ n)) (y n)) (d (κ n)*r n/2) := by
      rintro _ ⟨z,hz,rfl⟩
      apply mem_closedBall.2
      rw [dist_eq_norm]
      change ‖c (κ n) + d (κ n) • z - (c (κ n) + d (κ n) • y n)‖ ≤ d (κ n)*r n/2
      rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (hd (κ n))]
      convert mul_le_mul_of_nonneg_left (mem_closedBall.1 hz.2) (hd (κ n)).le using 1
      · rw [dist_eq_norm]
      · ring
    have hAreaLT : ∀ᶠ n in atTop, volume.real (Q n) < δ'/(2*Cg) := by
      have hR : Tendsto (fun n ↦ d (κ n)*r n/2) atTop (𝓝 0) := by
        simpa only [Function.comp_apply,mul_zero,zero_div] using
          (((hd₀.comp hκ.tendsto_atTop).mul hr₀).div_const 2)
      have hV : Tendsto (fun n ↦ (d (κ n)*r n/2)^2 * Real.pi) atTop (𝓝 0) := by
        simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using (hR.pow 2).mul_const Real.pi
      filter_upwards [hV.eventually (gt_mem_nhds (div_pos hδ' (by positivity : 0 < 2*Cg)))] with n hn
      refine (measureReal_mono (hBall n) measure_closedBall_lt_top.ne).trans_lt ?_
      rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (show 0 ≤ d (κ n)*r n/2 from (div_pos (mul_pos (hd (κ n)) (hr n)) (by norm_num)).le)]
      simpa using hn
    filter_upwards [hMass,hAreaLT] with n hn hLT
    have hQO : Q n ⊆ O (κ n) := by simpa only [Q,StripCompactness.affineFootprint,StableExtraction.planeRescale] using hn.1
    have hQS : Q n ⊆ HP ∩ O (κ n) := fun z hz ↦ ⟨hQHP n hz,hQO hz⟩
    have hQB : MapsTo Bsrc (Q n) Floer.closedStrip := fun z hz ↦ (hSMap (κ n) (hQS hz)).1
    refine ⟨originalNeckProbeFootprint_subset (s (κ n)) hQB,?_⟩
    have hM : δ' ≤ ∫ z in Q n, a (κ n) z := by
      simpa only [Q,StripCompactness.affineFootprint,StableExtraction.planeRescale] using hn.2
    have hUpp := hM.trans (hCmp (κ n) (Q n) (hComp n).measurableSet hQS).2
    have hM' : δ'/(2*Cg) ≤ ∫ z in Q n,m (κ n) z := by
      have h' := (div_le_iff₀ hCg).2 (by simpa only [mul_comm Cg] using hUpp)
      have heq : δ' / Cg = 2*(δ'/(2*Cg)) := by field_simp
      rw [heq] at h'
      linarith
    exact hM'.trans_eq (integral_original_neck_probe u σ s (κ n)
      (measurePreserving_boundarySourceAffine top p) (measurableEmbedding_boundarySourceAffine top p) hQB)
  · obtain ⟨κ,V',T',hκ,hV',hVK,hVCR,hVTrace,hVal,_,_,hδArea,_,_,hJets,hInt,hArea⟩ := hDisc
    right
    let Γ : ℂ → R2 × M := Subtype.val ∘ V'
    obtain ⟨hΓ,hGCR⟩ := selected_open_boundary_graph_project_equation J U V' hV' hVCR
    have hVala : TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ f (κ n) ∘ aff (c (κ n)) (d (κ n))) (e ∘ Γ) atTop (HP \ Z) := by
      rw [tendstoLocallyUniformlyOn_iff_filter] at hVal ⊢
      intro z hz
      apply (hVal z hz).congr
      rw [eventually_prod_iff]
      let T := HP ∩ closedBall z 1
      have hT : IsCompact T := (isCompact_closedBall _ _).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall) inter_subset_right
      refine ⟨_,hκ.tendsto_atTop.eventually (hEx T hT),fun q ↦ q ∈ T,?_,?_⟩
      · exact (nhdsWithin_mono z sdiff_subset) (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (closedBall_mem_nhds z one_pos)))
      · intro n hn q hq
        have hqp : aff (c (κ n)) (d (κ n)) q ∈ HP := by
          change 0 ≤ (aff (c (κ n)) (d (κ n)) q).im
          simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,
            Complex.smul_im,smul_eq_mul] using mul_nonneg (hd (κ n)).le hq.1
        simp only [Function.comp_apply,eU]
        rw [show (W (κ n) (aff (c (κ n)) (d (κ n)) q) : R2 × M) =
          f (κ n) (aff (c (κ n)) (d (κ n)) q) from hRead _ ⟨hqp,hn hq⟩]
    have hBase' (z : ℂ) (hz : z ∈ HP \ Z) : (gauge (Γ z)).1 = p := by
      have he := he.isEmbedding
      have hL := ((continuous_fst.comp gauge.contMDiff.continuous).tendsto (Γ z)).comp
        (he.isInducing.tendsto_nhds_iff.2 (hVala.tendsto_at hz))
      have hL' : Tendsto (fun n ↦ Bsrc (aff (c (κ n)) (d (κ n)) z)) atTop (𝓝 (gauge (Γ z)).1) := by
        refine hL.congr (fun n ↦ ?_)
        let x := Bsrc (aff (c (κ n)) (d (κ n)) z)
        change (gauge (gauge.symm (x,w (κ n) x))).1 = x
        rw [gauge.apply_symm_apply]
      have hC : Tendsto (fun n ↦ aff (c (κ n)) (d (κ n)) z) atTop (𝓝 0) := by
        simpa only [StableExtraction.planeRescale,Function.comp_apply,zero_smul,add_zero]
          using (hc.comp hκ.tendsto_atTop).add ((hd₀.comp hκ.tendsto_atTop).smul_const z)
      exact tendsto_nhds_unique hL' (((boundarySourceAffine_smooth top p).continuous.tendsto' _ _
        (boundarySourceAffine_zero top p)).comp hC)
    have hBase (z : ℂ) (hz : z ∈ HP) : (gauge (Γ z)).1 = p := by
      let t (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
      let q (n : ℕ) : ℂ := z+(t n:ℂ)
      have hTlim : Tendsto t atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hQlim : Tendsto q atTop (𝓝 z) := by
        simpa only [q,Complex.ofReal_zero,Function.comp_def,add_zero] using
          tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hTlim :
            Tendsto (fun n ↦ (t n:ℂ)) atTop (𝓝 (0:ℂ)))
      have hHPq (n : ℕ) : q n ∈ HP := by
        change 0 ≤ (z+(t n:ℂ)).im
        simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (show 0 ≤ z.im from hz)
      have hInject : Injective q := by
        intro i j hij
        have hQ' : (t i:ℂ) = t j := add_left_cancel hij
        have hR : t i = t j := congrArg Complex.re hQ'
        have hN : (i:ℝ) = j := add_right_cancel (inv_injective hR)
        exact_mod_cast hN
      have hZFinite : (q ⁻¹' Z).Finite := F.finite_toSet.preimage hInject.injOn
      have hNot : ∀ᶠ n in atTop, q n ∉ Z := by
        simpa only [Nat.cofinite_eq_atTop,mem_preimage] using hZFinite.eventually_cofinite_notMem
      have hT : Tendsto q atTop (𝓝[HP] z) :=
        tendsto_nhdsWithin_iff.2 ⟨hQlim,Eventually.of_forall hHPq⟩
      refine tendsto_nhds_unique
        (((continuous_fst.comp gauge.contMDiff.continuous).continuousAt.comp_continuousWithinAt
          (hΓ.continuousOn z hz)).tendsto.comp hT) (tendsto_const_nhds.congr' ?_)
      exact hNot.mono fun n hn ↦ (hBase' (q n) ⟨hHPq n,hn⟩).symm
    let W' (n : ℕ) := W (κ n) ∘ aff (c (κ n)) (d (κ n))
    have hW' (n : ℕ) : ContMDiffOn IC Ig ∞ (W' n) (HP ∩ aff (c (κ n)) (d (κ n)) ⁻¹' O (κ n)) :=
      (boundary_comparable_affine_window_data (form := ΩU) (hCut' (κ n)).1 (hWS (κ n))
        (hCR (κ n)) (hTraceW (κ n)) (hCW (κ n)) (hcR (κ n)) (hd (κ n))).2.1
    have hR' (n : ℕ) : EqOn ((Subtype.val : U → R2 × M) ∘ W' n)
        (gauge.symm ∘ fixedPhysicalGraph (w (κ n)) ∘ Bsrc ∘ aff (c (κ n)) (d (κ n)))
        (HP ∩ aff (c (κ n)) (d (κ n)) ⁻¹' O (κ n)) := by
      intro z hz
      have hz' : aff (c (κ n)) (d (κ n)) z ∈ HP := by
        change 0 ≤ (aff (c (κ n)) (d (κ n)) z).im
        simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,
          Complex.smul_im,smul_eq_mul] using mul_nonneg (hd (κ n)).le hz.1
      exact hRead (κ n) ⟨hz',hz.2⟩
    let v := fun z ↦ (gauge (Γ z)).2
    have hConv := tendsto_signed_comparable_native_density_on_compact_readback hΩ.isNondegenerate D' gauge
      (P := (Subtype.val : U → R2 × M)) contMDiff_subtype_val heU.isEmbedding top hp
      (u := w ∘ κ) (V := V ∘ κ) (fun n ↦ hV (κ n)) (fun n ↦ hW (κ n)) (fun n ↦ hEq (κ n))
      (m := m ∘ κ) (fun n ↦ hMInt (κ n)) (fun n z _ hz ↦ hNative (κ n) z hz)
      (c := c ∘ κ) (fun n ↦ hcR (κ n)) (d := d ∘ κ) (fun n ↦ hd (κ n)) (Z := Z)
      F.finite_toSet (W := W') hW' hR'
      (fun Q hQ _ ↦ hκ.tendsto_atTop.eventually (hEx Q hQ))
      hV' hBase hGCR hVal (fun q ↦ hJets q 1)
    have hTests := selected_signed_comparable_native_trimmed_tests u (σ ∘ κ) (s ∘ κ) top hp
      (c := c ∘ κ) (d := d ∘ κ) (fun n ↦ hcR (κ n)) (hc.comp hκ.tendsto_atTop)
      (fun n ↦ hd (κ n)) (hd₀.comp hκ.tendsto_atTop) F (v := v) hConv
    let cp n := (s (κ n):ℂ) + LInv (Bsrc (c (κ n)))
    let rp n := if top then -d (κ n) else d (κ n)
    obtain ⟨hv,hvCR⟩ := frozen_physical_equation_of_graph gauge hΩ.isNondegenerate D'
      (uniqueDiffOn_setOfPred_le_im (0:ℝ)).uniqueMDiffOn hΓ hBase hGCR
    obtain ⟨hVInt,_⟩ := native_signed_comparable_integrable_area_of_trimmed_tests Ω u (σ ∘ κ)
      (hv.mono sdiff_subset) (continuation_frozen_tame D' p) (fun z hz ↦ hvCR z hz.1) hTests
      (hκ.tendsto_atTop.eventually hB)
    have hΓK : MapsTo v HP K := by
      intro z hz
      obtain ⟨u,hu,hu'⟩ := hVK hz
      change gauge.symm u = ((V' z : U) : R2 × M) at hu'
      change (gauge ((V' z : U) : R2 × M)).2 ∈ K
      rw [← hu',gauge.apply_symm_apply]
      exact hu.2
    have hΓTrace (z : ℂ) (hz : z.im = 0) : (Γ z).2 ∈ range j₀ := by
      have h := hVTrace z hz
      rw [hjUR] at h
      change (Γ z) ∈ range j at h
      rw [hrj] at h
      exact h.2
    have hNC : ∃ x ∈ HP, ∃ y ∈ HP, Γ x ≠ Γ y := by
      obtain ⟨x,hx,y,hy,hn⟩ :=
        charged_halfPlane_nonconstant (div_pos hδ hCb) (hδArea.trans_eq hArea)
      exact ⟨x,hx,y,hy,fun h ↦ hn (Subtype.ext h)⟩
    have hFinish' := hFinish (Γ := Γ) (by simpa only [Complex.equivRealProdCLM.apply_symm_apply] using hp)
      hΓ (by simpa only [Complex.equivRealProdCLM.apply_symm_apply] using hBase)
      hGCR hΓTrace hΓK hVInt hNC
    obtain ⟨disc,hNC',hPos,hDiscRead,hDiscArea,_hMark,hDiscK⟩ := hFinish'
    have hS (n : ℕ) : rp n ≠ 0 := by cases top <;> simp [rp,(hd (κ n)).ne']
    let C' : NativeTrimmedPayloadChart u (σ ∘ κ) D' p lo hi K :=
      ⟨cp,rp,HP,F,v,Or.inr rfl,Eventually.of_forall hS,hVInt,
        ⟨.disc top hp disc hNC' hPos,hDiscK,rfl,hDiscRead,hDiscArea,
          boundary_bubble_tendsto_infinity_mark disc.val hDiscRead⟩,hTests⟩
    have hHPclosed : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
    have hThick : HP ⊆ closure (interior HP) := by
      simpa only [boundaryHalfPlane,univ_inter] using
        subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
    have hLocalWindow (z : ℂ) : ∀ᶠ n in atTop, HP ∩ ball z 1 ⊆
        HP ∩ aff (c (κ n)) (d (κ n)) ⁻¹' O (κ n) := by
      filter_upwards [hκ.tendsto_atTop.eventually (hEx (closedBall z 1) (isCompact_closedBall _ _))]
        with n hn q hq
      exact ⟨hq.1,hn (ball_subset_closedBall hq.2)⟩
    have hSm (z : ℂ) (_ : z ∈ HP \ (F : Set ℂ)) :
        ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ContMDiffOn IC Ig ∞ (W' n) (HP ∩ ball z R) :=
      ⟨1,one_pos,(hLocalWindow z).mono fun n hn ↦ (hW' n).mono hn⟩
    let read : U → M := Prod.snd ∘ gauge ∘ (Subtype.val : U → R2 × M)
    have hRaw (n : ℕ) (z : ℂ)
        (hz : z ∈ HP ∩ aff (c (κ n)) (d (κ n)) ⁻¹' O (κ n)) :
        (read ∘ W' n) z = nativeOriginalPhysicalAffineMap u (σ ∘ κ) cp rp n z := by
      change (gauge (((Subtype.val : U → R2 × M) ∘ W' n) z)).2 = _
      rw [hR' n hz]
      simp only [Function.comp_apply,gauge.apply_symm_apply]
      change w (κ n) (Bsrc (aff (c (κ n)) (d (κ n)) z)) =
        stripMap (u (σ (κ n))).map (L (aff (cp n) (rp n) z))
      rw [compact_boundary_comparable_signed_source top p (c (κ n)) (d (κ n)) (s (κ n)) z]
      exact selectedBubbleWindowMap_eq u σ s (κ n) _
    have hRead' (z : ℂ) (_ : z ∈ HP \ (F : Set ℂ)) :
        ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
          EqOn (read ∘ W' n) (nativeOriginalPhysicalAffineMap u (σ ∘ κ) cp rp n) (HP ∩ ball z R) :=
      ⟨1,one_pos,(hLocalWindow z).mono fun n hn q hq ↦ hRaw n q (hn hq)⟩
    have hJetOrig : NativePhysicalAffineMapReadback u (σ ∘ κ) cp rp v HP F := by
      change NativePhysicalAffineMapReadback u (σ ∘ κ) cp rp (read ∘ V') HP F
      exact nativePhysicalAffineMapReadback_of_graph_jets
        (show ContMDiff Ig I ∞ read from contMDiff_snd.comp (gauge.contMDiff.comp contMDiff_subtype_val))
        heU.isEmbedding hHPclosed (convex_halfSpace_im_ge 0) (uniqueDiffOn_setOfPred_le_im 0) hThick
        hSm (hV'.mono sdiff_subset) hVal hJets hRead'
    obtain ⟨hFence,hShape,hAnch⟩ := compact_boundary_comparable_actual_geometry top p hp (s ∘ κ)
      (c := c ∘ κ) (d := d ∘ κ) (fun n ↦ hcR (κ n)) (hc.comp hκ.tendsto_atTop)
      (fun n ↦ hd (κ n)) (hd₀.comp hκ.tendsto_atTop)
    exact ⟨κ,hκ,C',rfl,rfl,rfl,rfl,hFence,hShape,hJetOrig,hAnch⟩

end General
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_boundary_comparable_actual_disc_or_smaller_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_boundary_comparable_actual_disc_or_smaller_charge
