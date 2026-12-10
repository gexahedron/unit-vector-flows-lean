module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps
public import JainFirst.Native.StripAnalysis.StripFibreCutOperator
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2FibreFieldTransport

/-!
# Actual unweighted translations of the original ordinary cutoff fields

UNCOMPILED RESEARCH CANDIDATE. The geometric C, Q, T and delta are fixed.
The SAME StripFibreMap values are used at weight zero; their uniform
source bounds are derived again from their actual full first-jet bounds.
Only the production unweighted source and target translations are used.
The final smooth-weight return remains the existing exact production
theorem; no inverse for the directional source map is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section ActualTranslations

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {P Q : Bool → ℝ → Submodule ℝ V}

/-- The actual forward patch transports all three translated jet slots
through the literal changing frame. -/
theorem ordinaryCutoff_nativeFibrePatch_ae
    (a : ℝ) (A : StripFibreMap (shiftedStripPlanes P a) Q)
    (x : StripW1p 0 P p) :
    (nativeFibrePatch (P := P) (Q := Q) p a A x).val =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ stripFibreJetField A.toFun z (x.val (z + (a, 0))) := by
  let y := translateStripSource P a p x
  filter_upwards [stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound
      0 (shiftedStripPlanes P a) Q A.mapsPlanes p y,
    translateStripSource_ae P a p x] with z hA hy
  change (nativeFibrePatch (P := P) (Q := Q) p a A x).val z = _ at hA
  change y.val z = x.val (z + (a, 0)) at hy
  rw [hA, hy]

/-- The reverse cut uses the genuine inverse source translation. Its
full jet is evaluated at the corresponding original component point. -/
theorem ordinaryCutoff_nativeFibreSourceCut_ae
    (a : ℝ) (D : StripFibreMap Q (shiftedStripPlanes P a))
    (x : StripW1p 0 Q p) :
    (nativeFibreSourceCut (P := P) (Q := Q) p a D x).val =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ stripFibreJetField D.toFun (z + (-a, 0)) (x.val (z + (-a, 0))) := by
  let y := D.sourceMap 0 p x
  have hy := stripFibreFieldTransport_ae D.toFun D.smooth D.jetBound
    0 Q (shiftedStripPlanes P a) D.mapsPlanes p x
  filter_upwards [untranslateStripSource_ae p P a y,
    (measurePreserving_nativeStripShift (-a)).quasiMeasurePreserving.ae_eq_comp hy]
    with z hu hD
  change (nativeFibreSourceCut (P := P) (Q := Q) p a D x).val z = y.val (z + (-a, 0)) at hu
  simp only [Function.comp_apply] at hD
  rw [hu]
  exact hD

/-- Bounds for the actual four translated completed maps follow from
the actual cutoff-field jets, with no new comparison or inverse input. -/
private theorem ordinaryCutoff_unweighted_norms
    (a R : ℝ) (A : StripFibreMap (shiftedStripPlanes P a) Q)
    (D : StripFibreMap Q (shiftedStripPlanes P a))
    {B : ℝ} (hB : 0 ≤ B) (hR : 64 ≤ R)
    (hSize : ∀ z ∈ Floer.openStrip,
      ‖A.toFun z‖ ≤ B ∧
        ‖fderiv ℝ A.toFun z‖ ≤ B + (64 * cutoffDerivativeBound / R) * B ∧
      ‖D.toFun z‖ ≤ B ∧
        ‖fderiv ℝ D.toFun z‖ ≤ B + (64 * cutoffDerivativeBound / R) * B) :
    ‖A.sourceMap 0 p‖ ≤ B * (2 + cutoffDerivativeBound) ∧
    ‖D.sourceMap 0 p‖ ≤ B * (2 + cutoffDerivativeBound) ∧
    ‖A.targetMap p‖ ≤ B ∧ ‖D.targetMap p‖ ≤ B ∧
    ‖nativeFibrePatch (P := P) (Q := Q) p a A‖ ≤ B * (2 + cutoffDerivativeBound) ∧
    ‖nativeFibreSourceCut (P := P) (Q := Q) p a D‖ ≤ B * (2 + cutoffDerivativeBound) ∧
    ‖nativeFibreMerge (P := P) (Q := Q) p a A‖ ≤ B ∧ ‖nativeFibreCut (P := P) (Q := Q) p a D‖ ≤ B := by
  have hRpos : 0 < R := by linarith
  have hk : 64 * cutoffDerivativeBound / R ≤ cutoffDerivativeBound := by
    apply (div_le_iff₀ hRpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hR cutoffDerivativeBound_nonneg]
  have hBsource : 0 ≤ B * (2 + cutoffDerivativeBound) :=
    mul_nonneg hB (add_nonneg (by norm_num) cutoffDerivativeBound_nonneg)
  have hAsum (z) (hz : z ∈ Floer.openStrip) :
      ‖A.toFun z‖ + ‖fderiv ℝ A.toFun z‖ ≤ B * (2 + cutoffDerivativeBound) := by
    calc
      _ ≤ B + (B + (64 * cutoffDerivativeBound / R) * B) :=
        add_le_add (hSize z hz).1 (hSize z hz).2.1
      _ ≤ B + (B + cutoffDerivativeBound * B) :=
        add_le_add (le_refl _) (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk hB))
      _ = _ := by ring
  have hDsum (z) (hz : z ∈ Floer.openStrip) :
      ‖D.toFun z‖ + ‖fderiv ℝ D.toFun z‖ ≤ B * (2 + cutoffDerivativeBound) := by
    calc
      _ ≤ B + (B + (64 * cutoffDerivativeBound / R) * B) :=
        add_le_add (hSize z hz).2.2.1 (hSize z hz).2.2.2
      _ ≤ B + (B + cutoffDerivativeBound * B) :=
        add_le_add (le_refl _) (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk hB))
      _ = _ := by ring
  have hAsource := A.norm_sourceMap_le 0 p hBsource hAsum
  have hDsource := D.norm_sourceMap_le 0 p hBsource hDsum
  have hAtarget := A.norm_targetMap_le p hB (fun z hz ↦ (hSize z hz).1)
  have hDtarget := D.norm_targetMap_le p hB (fun z hz ↦ (hSize z hz).2.2.1)
  have hUntranslate : ‖untranslateStripSource (V := V) p P a‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [norm_untranslateStripSource_apply, one_mul]
  have hSourceCut : ‖nativeFibreSourceCut (P := P) (Q := Q) p a D‖ ≤ ‖D.sourceMap 0 p‖ := by
    change ‖(untranslateStripSource p P a).comp (D.sourceMap 0 p)‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hUntranslate)
  have hMerge : ‖nativeFibreMerge (P := P) (Q := Q) p a A‖ ≤ ‖A.targetMap p‖ := by
    change ‖(A.targetMap p).comp
      (nativeStripTranslateLp p a).toLinearIsometry.toContinuousLinearMap‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_nativeStripTranslateLp_le p a))
  exact ⟨hAsource, hDsource, hAtarget, hDtarget,
    (norm_nativeFibrePatch_le p a A).trans hAsource, hSourceCut.trans hDsource,
    hMerge.trans hAtarget, (norm_nativeFibreCut_le p a D).trans hDtarget⟩

end ActualTranslations

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance ordinaryUnweightedCutoffJetProper :
    ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × ((ℝ × ℝ) →L[ℝ] F))

-- Ambient variable commands spell the original model directly. This avoids
-- relying on captured model aliases in those commands; all objects are unchanged.
variable {P : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {K : ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ) (U : Set (RoundGraphSpatialFeature E))
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ) (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Dart E → Vec3) ρ))
  (hRecover : ∀ (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere),
    ‖sphereProductInclusion (Dart E) y -
      sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y -
        sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))
      ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
        sphereProductInclusion (Dart E) y -
          sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))) = y)
  (Brec : ℝ) (hBrec : 0 < Brec)
  (hRecovery : ∀ (shift : ℝ) (e : (ℝ × ℝ) → (Dart E → Vec3)) (z : ℝ × ℝ),
    z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
    ContDiffAt ℝ ∞ ξ z ∧
      ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brec * (‖e z‖ + ‖fderiv ℝ e z‖))
  (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ)
  (hTrace : ∀ (side : Bool) (s : ℝ) (y : Dart E → UnitSphere),
    y ∈ (mixedStageBoundaryBrane G φ stage side).support →
    let q : ChordInterval × ChordInterval :=
      (stripParameter s, if side then chordFinish else chordStart)
    ‖sphereProductInclusion (Dart E) y -
      sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < ε →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y -
        sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))
      ∈ C.planes side s)

include hρ hU hKU hQ hRecover hBrec hRecovery hε hερ hTrace in
/-- The SAME actual negative cutoff fields give all four production
unweighted translated maps, with constants independent of the neck.
The geometric original delta and the initial recovery are unchanged. -/
theorem exists_negative_originalOrdinary_unweighted_patch_cuts
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper input i.val}
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BN : BreakingBoundaryTraces TN.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : BN.start ≤ R,
      let W := TN.frames R (BN.start_le.trans hR)
      let ordinaryPlanes := fun side s ↦ C.planes side (s + R)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
      let k := 64 * cutoffDerivativeBound / R
      ∃ A : StripFibreMap ordinaryPlanes W.planes, ∃ D : StripFibreMap W.planes ordinaryPlanes,
        A.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • M z) ∧
        D.toFun = (fun z ↦ negativeWeight R z.1 • N z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
          ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
        ‖A.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖D.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
        ‖nativeFibrePatch (P := C.planes) (Q := W.planes) 4 R A‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 R D‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖nativeFibreMerge (P := C.planes) (Q := W.planes) 4 R A‖ ≤ B ∧ ‖nativeFibreCut (P := C.planes) (Q := W.planes) 4 R D‖ ≤ B ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
          A.toFun z (D.toFun z v) = negativeWeight R z.1 • v := by
  obtain ⟨B, hB, hMaps⟩ := exists_negative_originalOrdinary_cutoff_maps
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
    ε hε hερ hTrace TN BN hRate hcol
  refine ⟨B, hB, ?_⟩
  filter_upwards [hMaps, eventually_ge_atTop (64 : ℝ)] with R hMapsR hR64
  intro hR
  obtain ⟨A, D, hA, hD, hSize, _hAweighted, _hDweighted, _hAt, _hDt, hPart⟩ :=
    hMapsR hR
  obtain ⟨hAsource, hDsource, hAtarget, hDtarget, hPatch, hSourceCut, hMerge, hCut⟩ :=
    ordinaryCutoff_unweighted_norms (P := C.planes) 4 R R A D hB.le hR64 hSize
  exact ⟨A, D, hA, hD, hSize, hAsource, hDsource, hAtarget, hDtarget,
    hPatch, hSourceCut, hMerge, hCut, hPart⟩

include hρ hU hKU hQ hRecover hBrec hRecovery hε hερ hTrace in
/-- The SAME actual positive cutoff fields give all four production
unweighted translated maps, with constants independent of the neck.
The geometric original delta and the initial recovery are unchanged. -/
theorem exists_positive_originalOrdinary_unweighted_patch_cuts
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper o.val output}
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BP : BreakingBoundaryTraces TP.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : BP.start ≤ R,
      let W := TP.frames R (BP.start_le.trans hR)
      let ordinaryPlanes := shiftedStripPlanes C.planes (-R)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
      let k := 64 * cutoffDerivativeBound / R
      ∃ A : StripFibreMap ordinaryPlanes W.planes, ∃ D : StripFibreMap W.planes ordinaryPlanes,
        A.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • M z) ∧
        D.toFun = (fun z ↦ positiveWeight R z.1 • N z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
          ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
        ‖A.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖D.sourceMap 0 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
        ‖nativeFibrePatch (P := C.planes) (Q := W.planes) 4 (-R) A‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 (-R) D‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖nativeFibreMerge (P := C.planes) (Q := W.planes) 4 (-R) A‖ ≤ B ∧ ‖nativeFibreCut (P := C.planes) (Q := W.planes) 4 (-R) D‖ ≤ B ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
          A.toFun z (D.toFun z v) = positiveWeight R z.1 • v := by
  obtain ⟨B, hB, hMaps⟩ := exists_positive_originalOrdinary_cutoff_maps
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
    ε hε hερ hTrace TP BP hRate hcol
  refine ⟨B, hB, ?_⟩
  filter_upwards [hMaps, eventually_ge_atTop (64 : ℝ)] with R hMapsR hR64
  intro hR
  simp only [sub_eq_add_neg] at hMapsR
  obtain ⟨A, D, hA, hD, hSize, _hAweighted, _hDweighted, _hAt, _hDt, hPart⟩ :=
    hMapsR hR
  obtain ⟨hAsource, hDsource, hAtarget, hDtarget, hPatch, hSourceCut, hMerge, hCut⟩ :=
    ordinaryCutoff_unweighted_norms (P := C.planes) 4 (-R) R A D hB.le hR64 hSize
  exact ⟨A, D, hA, hD, hSize, hAsource, hDsource, hAtarget, hDtarget,
    hPatch, hSourceCut, hMerge, hCut, hPart⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
