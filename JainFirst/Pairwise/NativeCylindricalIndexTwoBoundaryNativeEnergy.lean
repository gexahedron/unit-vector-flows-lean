module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNativeReadback
public import JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Analysis.CompactRangeDerivativeLp
public import JainFirst.Analysis.StripExponentialLp
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Finite longitudinal velocity of the exact native cylindrical splice.
The two original smooth exterior readouts use their original retained
profile jets, and the neck contributes only a bounded compact band. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance cylindricalEnergyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem memLp_shiftedCylindricalAmbient_longitudinal
    {E W X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (χ : Point → X) (hχC : ContDiffOn ℝ ∞ χ closedStrip)
    (F : X × E → W) (hF : ContDiff ℝ ∞ F) (K₀ : Set X) (hK₀ : IsCompact K₀) (hKχ : range χ ⊆ K₀)
    (a : ℝ) (e : E ≃L[ℝ] E) (ξ : Point →ᵇ E)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hξs : MemLp (fun z ↦ fderiv ℝ ξ z ds) 2 ν)
    (hχs : MemLp (fun w ↦ fderivWithin ℝ χ closedStrip w ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (fun w : Point ↦ F (χ (w+(a,0)),e (ξ w))) z ds) 2 ν := by
  let χ' (z : Point) := χ (z+(a,0))
  let ξ' (z : Point) := e (ξ z)
  let q (z : Point) := (χ' z,ξ' z)
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hShift (z : Point) (hz : z ∈ openStrip) : z+(a,0) ∈ openStrip := by
    change (z+(a,0)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hχ : ContDiffOn ℝ ∞ χ openStrip := hχC.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hχ' : ContDiffOn ℝ ∞ χ' openStrip :=
    hχ.comp (contDiff_id.add contDiff_const).contDiffOn hShift
  have hξ' : ContDiffOn ℝ ∞ ξ' openStrip :=
    e.contDiff.comp_contDiffOn hξ
  have hχs' : MemLp (fun z ↦ fderiv ℝ χ' z ds) 2 ν := by
    apply MemLp.ae_eq ?_ (hχs.comp_measurePreserving (measurePreserving_nativeStripShift a))
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have ht : HasFDerivAt (fun w : Point ↦ w+(a,0)) (ContinuousLinearMap.id ℝ Point) z :=
      (hasFDerivAt_id z).add_const _
    have hd := ((hχ (z+(a,0)) (hShift z hz)).contDiffAt (ho.mem_nhds (hShift z hz))).differentiableAt (by simp)
    symm
    change fderiv ℝ (χ ∘ fun w : Point ↦ w+(a,0)) z ds =
      fderivWithin ℝ χ closedStrip (z+(a,0)) ds
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds (hShift z hz)),
      (hd.hasFDerivAt.comp z ht).fderiv,ContinuousLinearMap.comp_id]
  have hξs' : MemLp (fun z ↦ fderiv ℝ ξ' z ds) 2 ν := by
    apply MemLp.ae_eq ?_ (e.toContinuousLinearMap.comp_memLp' hξs)
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have hd := ((hξ z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    symm
    change fderiv ℝ (e.toContinuousLinearMap ∘ ξ) z ds = e (fderiv ℝ ξ z ds)
    rw [(e.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  have hqd : MemLp (fun z ↦ fderiv ℝ q z ds) 2 ν := by
    have hProd : MemLp (fun z ↦ (fderiv ℝ χ' z ds,fderiv ℝ ξ' z ds)) 2 ν := by
      apply (hχs'.norm.add hξs'.norm).of_le (hχs'.aestronglyMeasurable.prodMk hξs'.aestronglyMeasurable)
      apply ae_of_all
      intro z
      change max ‖fderiv ℝ χ' z ds‖ ‖fderiv ℝ ξ' z ds‖ ≤ ‖‖fderiv ℝ χ' z ds‖+‖fderiv ℝ ξ' z ds‖‖
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    apply MemLp.ae_eq ?_ hProd
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have d₀ := ((hχ' z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have d₁ := ((hξ' z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    exact DFunLike.congr_fun (d₀.hasFDerivAt.prodMk d₁.hasFDerivAt).fderiv ds |>.symm
  let K : Set (X × E) :=
    K₀ ×ˢ closedBall 0 (‖e.toContinuousLinearMap‖*‖ξ‖)
  have hK : IsCompact K :=
    hK₀.prod (isCompact_closedBall _ _)
  have hqK : MapsTo q openStrip K := by
    intro z _
    refine ⟨hKχ (mem_range_self (z+(a,0))),?_⟩
    rw [mem_closedBall_zero_iff]
    exact (e.toContinuousLinearMap.le_opNorm (ξ z)).trans
      (mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm z) (norm_nonneg _))
  exact memLp_fderiv_comp_apply_of_compact_range F hF q openStrip ho ((hχ'.prodMk hξ').of_le (by simp))
    K hK hqK ds 2 hqd

section ProfileEnergy

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W) (u : C(Square,M))
  (F : CobordismFixedBoundaryAmbientFrame i u)

set_option quotPrecheck false in
local notation "endSide" d:max => (if d then chordFinish else chordStart)
set_option quotPrecheck false in
local notation "endFilter" d:max => (if d then (atTop : Filter ℝ) else atBot)

/-- The original ambient/map-frame feature is square-integrably varying
in the longitudinal direction. Its actual selected first-jet comparison
has no stationary longitudinal derivative, and the original positive
rate controls both full tails. -/
theorem memLp_selectedCylindrical_feature_longitudinal_two
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip) {r : ℝ} (hr : 0 < r)
    (hRead : ∀ d : Bool,
      CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (endSide d,stripTransportMidpoint)) (!d) r)
    (hFrame : ∀ d : Bool,
      CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r*|s|))) :
    MemLp (fun z ↦ fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u F.matrix)
      closedStrip z ds) 2 ν := by
  let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
  let f (z : Point) := fderivWithin ℝ χ closedStrip z ds
  have hc := contDiffOn_cobordismFixedBoundary_physicalFeatures i u F hu
  have hf : ContinuousOn f closedStrip :=
    (hc.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  have hTail (d : Bool) : ∃ B > (0 : ℝ), ∀ᶠ s in endFilter d, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (s,t)‖ ≤ B * Real.exp (-(r*|s|)) := by
    obtain ⟨B,hB,hJ⟩ := originalFeatureJet_exp_limit i u F hu d (hRead d) (hFrame d)
    refine ⟨B,hB,?_⟩
    filter_upwards [hJ] with s hst t ht
    let L := (fderiv ℝ (originalLimitFeature i u F d) t).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL : L ds = 0 := by
      change (fderiv ℝ (originalLimitFeature i u F d) t) 0 = 0
      exact map_zero _
    have hJ' : ‖fderivWithin ℝ χ closedStrip (s,t) - L‖ ≤ B*Real.exp (-r*|s|) :=
      (le_max_right _ _).trans (hst t ht)
    have hd := (fderivWithin ℝ χ closedStrip (s,t) - L).le_opNorm ds
    have hD : ‖ds‖ = 1 := by norm_num [Prod.norm_def]
    have hd' : ‖f (s,t)‖ ≤ ‖fderivWithin ℝ χ closedStrip (s,t) - L‖ := by
      simpa only [f,sub_apply,hL,sub_zero,hD,mul_one] using hd
    simpa only [neg_mul] using hd'.trans hJ'
  obtain ⟨Bplus,hBplus,hplus⟩ := hTail true
  obtain ⟨Bminus,hBminus,hminus⟩ := hTail false
  obtain ⟨cplus,hcplus⟩ := eventually_atTop.1 hplus
  obtain ⟨cminus,hcminus⟩ := eventually_atBot.1 hminus
  let R := max 0 (max cplus (-cminus))
  apply memLp_strip_of_exp_decay hf hr (C := max Bplus Bminus) (R := R) _ 2
  intro z hz hFar
  by_cases hs : 0 ≤ z.1
  · have hc : cplus ≤ z.1 := by
      rw [abs_of_nonneg hs] at hFar
      exact ((le_max_left cplus (-cminus)).trans (le_max_right _ _)).trans hFar
    exact (hcplus z.1 hc z.2 hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have hc : z.1 ≤ cminus := by
      have hh := ((le_max_right cplus (-cminus)).trans (le_max_right (0 : ℝ) _)).trans hFar
      rw [abs_of_neg (lt_of_not_ge hs)] at hh
      linarith
    exact (hcminus z.1 hc z.2 hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end ProfileEnergy

section NativeEnergy

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W)
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {PL PR planes : Bool → ℝ → Submodule ℝ E}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)

local notation "χ₀" => cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix
local notation "χ₁" => cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix

/-- The selected nonlinear tube's actual ambient longitudinal derivative
is square integrable. The only exterior input is the original selected
components' physical feature velocities; for the unknown correction,
the same positive weighted source implies the unweighted L² bound. -/
theorem memLp_cylindricalSplice_ambient_longitudinal_two
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (C : SpatialStripTube I (M := M) δ planes)
    (hC : C.tube = DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ)
    (hRad₀ : MapsTo eL (ball (0 : E) C.radius) (ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) C.radius) (ball 0 T₁.radius))
    (hδ : 0 < δ) (b : StripW1p δ planes 4) (hb : b ∈ C.region)
    (hξ : ContDiffOn ℝ ∞ (C.fullBoundedValue b : Point → E) closedStrip)
    (hSmooth : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (C.map b)) closedStrip)
    (hL₂ : MemLp (fun w ↦ fderivWithin ℝ χ₀ closedStrip w ds) 2 ν)
    (hR₂ : MemLp (fun w ↦ fderivWithin ℝ χ₁ closedStrip w ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (C.map b)) z ds) 2 ν := by
  let γ := i ∘ stripMap (C.map b)
  let ξ := C.fullBoundedValue b
  let f (z : Point) := T₀.smoothReadout (χ₀ (z+(ℓ,0)),eL (ξ z))
  let g (z : Point) := T₁.smoothReadout (χ₁ (z+(-ℓ,0)),eR (ξ z))
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hξs := (completed_value_and_velocity_memLp_two C hδ b hξ).2
  have hξi : ContDiffOn ℝ ∞ ξ openStrip := hξ.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc₀ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu
  have hc₁ := contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv
  have hf := memLp_shiftedCylindricalAmbient_longitudinal χ₀ hc₀ T₀.smoothReadout T₀.readout_smooth
    (range (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix))
    (isCompact_range (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix).continuous)
    (by rintro _ ⟨z,rfl⟩; exact ⟨(stripParameter z.1,chordParameter z.2),rfl⟩)
    ℓ eL ξ hξi hξs hL₂
  have hg := memLp_shiftedCylindricalAmbient_longitudinal χ₁ hc₁ T₁.smoothReadout T₁.readout_smooth
    (range (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix))
    (isCompact_range (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix).continuous)
    (by rintro _ ⟨z,rfl⟩; exact ⟨(stripParameter z.1,chordParameter z.2),rfl⟩)
    (-ℓ) eR ξ hξi hξs hR₂
  have hRead (z : Point) : ξ z ∈ ball (0 : E) C.radius := by
    change C.fullBoundedValue b z ∈ _
    rw [C.fullBoundedValue_apply]
    exact C.value_ball hb _
  have hL : EqOn γ f (closedStrip ∩ {z : Point | z.1 < -1}) := by
    intro z hz
    change i (stripMap (C.map b) z) = f z
    rw [C.stripMap_eq_tube_fullBoundedValue hb hz.1,hC,DirectSplice.tube_left ψ C₀.S C₁.S eL eR ℓ _ hz.2.le,
      ← C₀.S.compactTube_pullback,C₀.compactTube_eq]
    exact T₀.exact_readout (stripParameter (z+((ℓ,0) : Point)).1,chordParameter (z+((ℓ,0) : Point)).2)
      (eL (ξ z)) (hRad₀ (hRead z))
  have hR' : EqOn γ g (closedStrip ∩ {z : Point | 1 < z.1}) := by
    intro z hz
    change i (stripMap (C.map b) z) = g z
    rw [C.stripMap_eq_tube_fullBoundedValue hb hz.1,hC,DirectSplice.tube_right ψ C₀.S C₁.S eL eR ℓ _ hz.2.le,
      show z-(ℓ,0) = z+(-ℓ,0) by rw [sub_eq_add_neg,Prod.neg_mk,neg_zero],
      ← C₁.S.compactTube_pullback,C₁.compactTube_eq]
    exact T₁.exact_readout (stripParameter (z+((-ℓ,0) : Point)).1,chordParameter (z+((-ℓ,0) : Point)).2)
      (eR (ξ z)) (hRad₁ (hRead z))
  let K : Set Point := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hγ : ContDiffOn ℝ ∞ γ closedStrip :=
    ((i.contMDiff.comp_contMDiffOn hSmooth).contDiffOn)
  have hds : ContinuousOn (fun w : Point ↦ fderivWithin ℝ γ closedStrip w ds) closedStrip :=
    (hγ.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (hds.mono (fun _ hz ↦ hz.2))
  let B := |M|
  have hμ : ν K < (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ _) : ν K ≤ volume K).trans_lt hK.measure_lt_top
  have hB := memLp_indicator_const 2 hK.isClosed.measurableSet.nullMeasurableSet B (Or.inr hμ.ne)
  have hReg : ContDiffOn ℝ 1 γ openStrip := (hγ.of_le (by simp)).mono
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hMe : AEStronglyMeasurable (fun w : Point ↦ fderiv ℝ γ w ds) ν :=
    ((hReg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      continuousOn_const).aestronglyMeasurable ho.measurableSet
  apply ((hf.norm.add hg.norm).add hB).of_le hMe
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hc := stripClosed_mem_nhds hz
  have hi : 0 ≤ K.indicator (fun _ ↦ B) z := by
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      exact abs_nonneg _
    · rw [indicator_of_notMem h]
  have hN := add_nonneg (add_nonneg (norm_nonneg (fderiv ℝ f z ds))
    (norm_nonneg (fderiv ℝ g z ds))) hi
  change ‖fderiv ℝ γ z ds‖ ≤ ‖‖fderiv ℝ f z ds‖+‖fderiv ℝ g z ds‖+K.indicator (fun _ ↦ B) z‖
  rw [Real.norm_eq_abs,abs_of_nonneg hN]
  by_cases hl : z.1 < -1
  · have he : γ =ᶠ[𝓝 z] f :=
      Filter.mem_of_superset (inter_mem hc ((isOpen_Iio.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Iio (-1 : ℝ) from hl)))
        (fun _ hw ↦ hL hw)
    rw [he.fderiv_eq]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right hi)
  · by_cases hr : 1 < z.1
    · have he : γ =ᶠ[𝓝 z] g :=
        Filter.mem_of_superset (inter_mem hc ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Ioi (1 : ℝ) from hr)))
          (fun _ hw ↦ hR' hw)
      rw [he.fderiv_eq]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_add_of_nonneg_right hi)
    · have hzK : z ∈ K := ⟨⟨le_of_not_gt hl,le_of_not_gt hr⟩,Ioo_subset_Icc_self hz⟩
      rw [indicator_of_mem hzK,← fderivWithin_of_mem_nhds hc]
      exact ((hM z hzK).trans (le_abs_self _)).trans
        (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))


end NativeEnergy

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.memLp_selectedCylindrical_feature_longitudinal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.memLp_selectedCylindrical_feature_longitudinal_two

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.memLp_cylindricalSplice_ambient_longitudinal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.memLp_cylindricalSplice_ambient_longitudinal_two
