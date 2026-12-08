module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassJets
public import JainFirst.Unconditional.ContinuationBubbles.RescalingRefinementsNative
public import JainFirst.Unconditional.ContinuationBubbles.FootprintBudget
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Compact local masses of a graph rescaling are read in the actual
original density. The signed affine Jacobian is charged once and
the physical area uses no horizontal graph contribution. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable
  Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "L" => Complex.equivRealProdCLM
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod IR I
local notation "TG" => TangentBundle Ig (R2 × M)
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
local notation "aff" => StableExtraction.planeRescale

/-- The original physical affine footprint integral is the scalar
pullback of the actual native mass. At the null source edges using the
open-strip indicator does not affect the integral. -/
theorem integral_selected_native_affineFootprint
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A)
    (c : ℂ) {r : ℝ} (hr : r ≠ 0)
    (hStrip : physicalBubbleFootprint ((a n : ℂ) + c) r A ⊆ closedStrip) :
    (∫ q in physicalBubbleFootprint ((a n : ℂ) + c) r A,
      continuationDensity D (u (σ n)).map q) =
      ∫ z in A, r ^ 2 * selectedShiftedBubbleDensity u σ a n (aff c r z) := by
  let Q := physicalBubbleFootprint ((a n : ℂ) + c) r A
  have hNull : Q ∩ openStrip =ᵐ[volume] Q :=
    (closedStrip_ae_le_openStrip hStrip).mono fun q hq ↦ and_iff_left_of_imp hq
  have hpre : L ⁻¹' Q = affineFootprint ((a n : ℂ) + c) r A :=
    preimage_image_eq _ Complex.equivRealProdCLM.injective
  have h := continuationBubbleComplexDensity_integral (u (σ n)) Q
  rw [hpre,setIntegral_congr_set hNull] at h
  change (∫ q in Q, continuationDensity D (u (σ n)).map q) = _
  rw [← h]
  have hchange := integral_affineFootprint hA ((a n : ℂ) + c) hr
    (continuationBubbleComplexDensity (u (σ n)))
  change (∫ z in StripCompactness.affineFootprint ((a n : ℂ) + c) r A,
    continuationBubbleComplexDensity (u (σ n)) z) = _
  rw [hchange]
  apply setIntegral_congr_fun hA
  intro z _
  simp only [selectedShiftedBubbleDensity,StableExtraction.planeRescale,Complex.real_smul]
  congr 2
  abel

section Area

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Within-source derivatives of a true expanded affine window exist
jointly, including at the original closed edges. -/
private theorem selected_affine_graph_eventually_differentiable
    (G : Gauge) (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    {S : Set ℂ} {c : ℕ → ℂ} {r : ℕ → ℝ} {O : Set ℂ}
    (hMaps : ∀ R : ℝ, ∀ᶠ n in atTop,
      MapsTo (aff (c n) (r n)) (S ∩ ball 0 R) (complexStrip ∩ O)) :
    ∀ x ∈ S, ∀ᶠ y : ℕ × ℂ in atTop ×ˢ 𝓝[S] x,
      MDifferentiableWithinAt Ic Ig
        (selectedWindowGaugedComplexGraph G u σ a y.1 ∘ aff (c y.1) (r y.1)) S y.2 := by
  intro x hx
  let R := ‖x‖ + 1
  have hR : x ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (lt_add_one _)
  have hnear : S ∩ ball 0 R ∈ 𝓝[S] x :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hR))
  filter_upwards [(hMaps R).prod_mk hnear] with y hy
  have ha : ContMDiff Ic Ic ∞ (aff (c y.1) (r y.1)) :=
    (contDiff_const.add (contDiff_id.const_smul _)).contMDiff
  have hLocal := (selectedWindowGaugedComplexGraph_smooth G u σ a y.1).comp
    ha.contMDiffOn (fun _ hz ↦ (hy.1 hz).1)
  exact ((hLocal y.2 hy.2).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy.2.2)))

/-- Pass to a fixed compact subset of a real source chart, including a
trimmed subset with holes. The compact region need not be a ball or
avoid the closed source edge. Its charge equals the physical frozen area,
on the exact same original sequence and signed affine chart. -/
theorem tendsto_selected_native_affineFootprint_area
    (G : Gauge) (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {A : Set ℂ} (hA : IsCompact A) (hAS : A ⊆ S)
    {c : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) {O : Set ℂ}
    (hMaps : ∀ R : ℝ, ∀ᶠ n in atTop,
      MapsTo (aff (c n) (r n)) (S ∩ ball 0 R) (complexStrip ∩ O))
    (hInterior : ∀ᵐ z ∂volume.restrict A, S ∈ 𝓝 z ∧ ∀ᶠ n in atTop, aff (c n) (r n) z ∈ SO)
    (hNative : ∀ᶠ n in atTop, ∀ z ∈ SO ∩ O,
      LocalContinuationEquation D' (selectedBubbleWindowMap u σ a n) (L z) ∧
        selectedShiftedBubbleDensity u σ a n z =
          localContinuationDensity D' (selectedBubbleWindowMap u σ a n) (L z))
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ S)
    {p : R2} (hSource : ∀ z ∈ S, (G (Γ z)).1 = p)
    (hCR : ∀ z ∈ S, mfderivWithin Ic Ig Γ S z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D')
        (Γ z) (mfderivWithin Ic Ig Γ S z (1 : ℂ)))
    {e : R2 × M → Y} (he : IsEmbedding e)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ selectedWindowGaugedComplexGraph G u σ a n ∘ aff (c n) (r n))
      (e ∘ Γ) atTop S)
    (hJets : ∀ q, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1
        (extChartAt Ig q ∘ selectedWindowGaugedComplexGraph G u σ a n ∘ aff (c n) (r n)) S)
      (iteratedFDerivWithin ℝ 1 (extChartAt Ig q ∘ Γ) S) atTop
      (S ∩ Γ ⁻¹' (extChartAt Ig q).source)) :
    let v := fun z ↦ (G (Γ z)).2
    (∀ᶠ n in atTop, physicalBubbleFootprint ((a n : ℂ) + c n) (r n) A ⊆ closedStrip) ∧
    Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint ((a n : ℂ) + c n) (r n) A,
      continuationDensity D (u (σ n)).map q) atTop
      (𝓝 (∫ z in A, boundaryAreaDensity form v S z)) := by
  let g (n : ℕ) := aff (c n) (r n)
  let f := selectedBubbleWindowMap u σ a
  let W (n : ℕ) := selectedWindowGaugedComplexGraph G u σ a n ∘ g n
  let Q : TG → ℝ := physicalGraphVerticalDensity D' ∘ tangentMap Ig Ig G
  let v := fun z ↦ (G (Γ z)).2
  let b (n : ℕ) (z : ℂ) := (r n)^2 * selectedShiftedBubbleDensity u σ a n (g n z)
  have hQ : Continuous Q := (continuous_physicalGraphVerticalDensity D').comp
    (G.contMDiff.continuous_tangentMap (by simp))
  have hW := selected_affine_graph_eventually_differentiable G u σ a hMaps
  have hconv := footprint_density_locallyUniformlyOn_of_chart_jets (w := W)
    hS (hΓ.of_le (by simp)) hW he hVal hJets hQ (1 : ℂ)
  have hCont : ContinuousOn (Q ∘ footprintTangent (I := Ig) S Γ 1) S :=
    hQ.comp_continuousOn (footprintTangent_continuousOn hS (hΓ.of_le (by simp)) 1)
  have hSup : ∃ B ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ A, ‖Q (footprintTangent (I := Ig) S (W n) 1 z)‖ ≤ B := by
    obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn (hCont.mono hAS)
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1 (hconv.mono hAS)
    refine ⟨max (C+1) 0,le_max_right _ _,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn z hz
    have hd := hn z hz
    rw [dist_comm,dist_eq_norm] at hd
    have hB := (norm_le_norm_add_norm_sub'
      (Q (footprintTangent S (W n) 1 z)) (Q (footprintTangent S Γ 1 z))).trans
      (add_le_add (hC z hz) hd.le)
    exact hB.trans (le_max_left _ _)
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
  have hAB : A ⊆ S ∩ ball 0 (R+1) := fun z hz ↦
    ⟨hAS hz,mem_ball.2 ((mem_closedBall.1 (hR hz)).trans_lt (lt_add_one _))⟩
  have hAct : ∀ᶠ n in atTop, ∀ z ∈ A, g n z ∈ complexStrip ∩ O :=
    (hMaps (R+1)).mono fun _ hn z hz ↦ hn (hAB hz)
  have hStrip : ∀ᶠ n in atTop, physicalBubbleFootprint ((a n : ℂ) + c n) (r n) A ⊆ closedStrip := by
    filter_upwards [hAct] with n hn
    rintro _ ⟨q,⟨z,hz,rfl⟩,rfl⟩
    have hd := selectedWindow_real_mem_closed (hn z hz).1
    have heq : L ((a n : ℂ) + c n + (r n : ℂ) * z) = L (g n z) + (a n,0) := by
      rw [show (a n : ℂ) + c n + (r n : ℂ) * z = g n z + (a n : ℂ) by
        simp only [g,StableExtraction.planeRescale,Complex.real_smul]
        abel, map_add]
      rfl
    rw [heq]
    change ((L (g n z)) + (a n,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [closedStrip,Set.mem_ofPred_eq,Prod.snd_add,add_zero] using hd
  have hvSmooth := (frozen_physical_equation_of_graph G hf D' hS.uniqueMDiffOn hΓ hSource hCR)
  have hArea (z : ℂ) (hz : z ∈ S) :
      Q (footprintTangent S Γ 1 z) = boundaryAreaDensity form v S z := by
    change physicalGraphVerticalDensity D'
      (⟨G (Γ z),mfderiv Ig Ig G (Γ z) (mfderivWithin Ic Ig Γ S z (1 : ℂ))⟩ : TG) = _
    rw [physicalGraphVerticalDensity_eq,
      frozen_graph_mfderivWithin_push G hS.uniqueMDiffOn hΓ hSource hz (1 : ℂ),
      boundaryAreaDensity,hvSmooth.2 z hz]
    change form.eval₂ (v z) _ (D'.complexStructure.tangentEndomorphism (G (Γ z)) _) =
      form.eval₂ (v z) _ ((D'.complexStructure.freezeSmooth p).toEndomorphism (v z) _)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
      show G (Γ z) = (p,v z) from Prod.ext (hSource z hz) rfl]
    rfl
  have hEval (n : ℕ) (z : ℂ) (hzz : S ∈ 𝓝 z) (hz : g n z ∈ SO ∩ O)
      (hEq : LocalContinuationEquation D' (f n) (L (g n z)))
      (hDen : selectedShiftedBubbleDensity u σ a n (g n z) =
        localContinuationDensity D' (f n) (L (g n z))) :
      Q (footprintTangent S (W n) 1 z) = b n z := by
    have hfD : MDifferentiableAt IR I (f n) (L (g n z)) :=
      ((((u (σ n)).compactStripShift_smooth (a n)).mono
        (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
        ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hW' : MDifferentiableAt Ic Ig (W n) z := by
      have h₁ : MDifferentiableAt Ic Ig (selectedWindowGaugedComplexGraph G u σ a n) (g n z) :=
        ((((selectedWindowGaugedComplexGraph_smooth G u σ a n).mono
          (fun z (h : z ∈ SO) ↦ by
            change z.im ∈ Icc (0 : ℝ) 1
            exact Ioo_subset_Icc_self h)).contMDiffAt
          ((isOpen_Ioo.preimage continuous_im).mem_nhds hz.1)).mdifferentiableAt (by simp))
      exact h₁.comp z
        ((StableExtraction.hasDerivAt_planeRescale (c n) (r n) z).differentiableAt.restrictScalars
          (𝕜 := ℝ)).mdifferentiableAt
    have hExact : G ∘ W n = (fixedPhysicalGraph (f n) ∘ L) ∘ g n := by
      funext y
      exact G.apply_symm_apply _
    change physicalGraphVerticalDensity D'
      (⟨G (W n z),mfderiv Ig Ig G (W n z) (mfderivWithin Ic Ig (W n) S z (1 : ℂ))⟩ : TG) = _
    have hcomp : mfderiv Ic Ig (G ∘ W n) z (1 : ℂ) =
        mfderiv Ig Ig G (W n z) (mfderiv Ic Ig (W n) z (1 : ℂ)) :=
      DFunLike.congr_fun (mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hW') (1 : ℂ)
    rw [mfderivWithin_of_mem_nhds hzz,← hcomp,
      show G (W n z) = (G ∘ W n) z from rfl,hExact]
    exact (physicalGraphVerticalDensity_planeRescale hfD hEq).trans
      (congrArg (fun t ↦ (r n)^2 * t) hDen.symm)
  have hZero (n : ℕ) (z : ℂ) (hz : g n z ∉ SO) : b n z = 0 := by
    have hnot : g n z + (a n : ℂ) ∉ L ⁻¹' openStrip := by
      change (g n z + (a n : ℂ)).im ∉ Ioo (0 : ℝ) 1
      simpa only [mem_preimage,Complex.add_im,Complex.ofReal_im,add_zero] using hz
    simp only [b,selectedShiftedBubbleDensity,continuationBubbleComplexDensity,indicator_of_notMem hnot,mul_zero]
  have hMeasure (n : ℕ) : AEStronglyMeasurable (b n) (volume.restrict A) :=
    ((aemeasurable_const.mul
      ((selected_shifted_bubble_density_control u σ a n).1.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul volume (c n) (hr n)))).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  obtain ⟨B,hB,hSup⟩ := hSup
  have hBound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict A, ‖b n z‖ ≤ B := by
    filter_upwards [hAct,hNative,hSup] with n hn hEq hBnd
    filter_upwards [ae_restrict_mem hA.measurableSet,hInterior] with z hz hI
    by_cases hIn : g n z ∈ SO
    · obtain ⟨heq,hd⟩ := hEq (g n z) ⟨hIn,(hn z hz).2⟩
      rw [← hEval n z hI.1 ⟨hIn,(hn z hz).2⟩ heq hd]
      exact hBnd z hz
    · rw [hZero n z hIn,norm_zero]
      exact hB
  have hLim : ∀ᵐ z ∂volume.restrict A, Tendsto (fun n ↦ b n z) atTop
      (𝓝 (boundaryAreaDensity form v S z)) := by
    filter_upwards [ae_restrict_mem hA.measurableSet,hInterior] with z hz hI
    have hconvz := hconv.tendsto_at (hAS hz)
    rw [Function.comp_apply,hArea z (hAS hz)] at hconvz
    refine hconvz.congr' ?_
    filter_upwards [hAct,hNative,hI.2] with n hn hEq hIn
    obtain ⟨heq,hd⟩ := hEq (g n z) ⟨hIn,(hn z hz).2⟩
    exact hEval n z hI.1 ⟨hIn,(hn z hz).2⟩ heq hd
  have ht := tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hMeasure) ⟨B,hBound⟩ hLim
  refine ⟨hStrip,ht.congr' ?_⟩
  filter_upwards [hStrip] with n hn
  exact (integral_selected_native_affineFootprint u σ a n hA.measurableSet (c n) (hr n) hn).symm

end Area

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.integral_selected_native_affineFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.integral_selected_native_affineFootprint

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_selected_native_affineFootprint_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_selected_native_affineFootprint_area
