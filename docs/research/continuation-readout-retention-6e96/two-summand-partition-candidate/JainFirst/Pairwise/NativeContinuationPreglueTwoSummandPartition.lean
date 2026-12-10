module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps
public import JainFirst.Native.StripAnalysis.FibrePartition
public import JainFirst.Native.StripAnalysis.StripFibreCutOperator
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Floer.StripDomain

/-!
# The actual ordinary and central two-summand completed partition

UNCOMPILED RESEARCH CANDIDATE. Both map pairs come from the original
same-witness constructors. Their proved scalar contributions add to one;
production weak-value injectivity then gives the entire completed source
identity, and production Lp equality gives the target identity. The
ordinary source is shifted by the original sign of R, the central source
is unshifted, and one norm bound precedes R. No partition or inverse is
assumed as a new input.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Convert the proved two pointwise contributions into the actual
unweighted source and target identities, including the genuine reverse
ordinary translation. The production source proof retains all raw jets. -/
private theorem ordinaryCentral_completed_partition
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P₀ P₁ W : Bool → ℝ → Submodule ℝ E) (a : ℝ)
    (A₀ : StripFibreMap (shiftedStripPlanes P₀ a) W)
    (D₀ : StripFibreMap W (shiftedStripPlanes P₀ a))
    (A₁ : StripFibreMap P₁ W) (D₁ : StripFibreMap W P₁)
    (hPoint : ∀ z ∈ Floer.closedStrip, ∀ v : E,
      A₀.toFun z (D₀.toFun z v) + A₁.toFun z (D₁.toFun z v) = v) :
    (nativeFibrePatch (P := P₀) (Q := W) p a A₀).comp
        (nativeFibreSourceCut (P := P₀) (Q := W) p a D₀) +
        (A₁.sourceMap 0 p).comp (D₁.sourceMap 0 p) =
      ContinuousLinearMap.id ℝ (StripW1p 0 W p) ∧
    (nativeFibreMerge (P := P₀) (Q := W) p a A₀).comp
        (nativeFibreCut (P := P₀) (Q := W) p a D₀) +
        (A₁.targetMap p).comp (D₁.targetMap p) =
      ContinuousLinearMap.id ℝ (StripLp (E := E) p) := by
  classical
  let planes : Bool → Bool → ℝ → Submodule ℝ E :=
    fun b ↦ if b then P₁ else shiftedStripPlanes P₀ a
  let cuts : ∀ b, StripFibreMap W (planes b)
    | false => D₀
    | true => D₁
  let patches : ∀ b, StripFibreMap (planes b) W
    | false => A₀
    | true => A₁
  have hUniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  have hOpen : IsOpen Floer.openStrip := by
    change IsOpen ((fun z : ℝ × ℝ ↦ z.2) ⁻¹' Ioo (0 : ℝ) 1)
    exact isOpen_Ioo.preimage continuous_snd
  have hPart : ∀ᵐ z ∂volume.restrict Floer.openStrip, ∀ v : E,
      ∑ b, (patches b).toFun z ((cuts b).toFun z v) = v := by
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz v
    have hzClosed : z ∈ Floer.closedStrip := by
      change z.2 ∈ Icc (0 : ℝ) 1
      change z.2 ∈ Ioo (0 : ℝ) 1 at hz
      exact Ioo_subset_Icc_self hz
    simpa [hUniv, planes, cuts, patches] using hPoint z hzClosed v
  have hSource := stripFibrePartition_source cuts patches p 0 (le_refl 0) hPart
  have hTarget := stripFibrePartition_target cuts patches p hPart
  constructor
  · rw [nativeFibrePatch_comp_sourceCut p a A₀ D₀]
    simpa [hUniv, planes, cuts, patches] using hSource
  · rw [nativeFibreMerge_comp_cut p a A₀ D₀]
    simpa [hUniv, planes, cuts, patches] using hTarget


variable {V E F Y : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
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

local instance ordinaryCentralPartitionJetFProper :
    ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × ((ℝ × ℝ) →L[ℝ] F))

local instance ordinaryCentralPartitionJetYProper :
    ProperSpace (Y × ((ℝ × ℝ) →L[ℝ] Y)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] Y) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Y × ((ℝ × ℝ) →L[ℝ] Y))

-- Ambient variable commands spell the original model directly. This avoids
-- relying on captured model aliases in those commands; all objects are unchanged.
variable {P : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {D₀ : Floer.ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {Pminus Pplus : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {O Kfamily : Set (Dart E → UnitSphere)}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : HilbertParameters}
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
/-- The actual negative ordinary and central cuts form one bounded
two-summand partition on both completed unweighted spaces. The ordinary
coordinate is shifted by +R, and the original central state is unshifted.
All four maps are constructed from their literal readout fields. -/
theorem exists_negative_actual_twoSummand_partition
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip (family.data a) lower upper input i.val}
    (Ccentral : RetainedNativeChart (Z := Y × ((ℝ × ℝ) →L[ℝ] Y)) family δ
      lower upper lowerBrane upperBrane input i.val)
    (xcentral : StripW1p δ Ccentral.planes 4)
    (gcentral : ChartReadoutGeometry (X := Y) incl Ccentral)
    (hCore : xcentral ∈ Ccentral.tube.core)
    (hMap : Ccentral.tube.map xcentral = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BN : BreakingBoundaryTraces TN.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar (family.data a) lower upper
      P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : BN.start ≤ R,
      let W := TN.frames R (BN.start_le.trans hR)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let OrdFwd := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
      let OrdRev := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
      let CentralFwd := componentToPreglueReadout TN.coefficients gcentral W xcentral 0
      let CentralRev := preglueToComponentReadout TN.coefficients gcentral W xcentral 0
      let k := 64 * cutoffDerivativeBound / R
      ∃ AOrd : StripFibreMap (shiftedStripPlanes C.planes R) W.planes,
      ∃ DOrd : StripFibreMap W.planes (shiftedStripPlanes C.planes R),
      ∃ ACentral : StripFibreMap Ccentral.planes W.planes,
      ∃ DCentral : StripFibreMap W.planes Ccentral.planes,
        AOrd.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • OrdFwd z) ∧
        DOrd.toFun = (fun z ↦ negativeWeight R z.1 • OrdRev z) ∧
        ACentral.toFun = (fun z ↦ negativeCentralGuard R z.1 • CentralFwd z) ∧
        DCentral.toFun = (fun z ↦ (1 - negativeWeight R z.1) • CentralRev z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖AOrd.toFun z‖ ≤ B ∧ ‖fderiv ℝ AOrd.toFun z‖ ≤ B + k * B ∧
          ‖DOrd.toFun z‖ ≤ B ∧ ‖fderiv ℝ DOrd.toFun z‖ ≤ B + k * B ∧
          ‖ACentral.toFun z‖ ≤ B ∧ ‖fderiv ℝ ACentral.toFun z‖ ≤ B + k * B ∧
          ‖DCentral.toFun z‖ ≤ B ∧ ‖fderiv ℝ DCentral.toFun z‖ ≤ B + k * B) ∧
        ‖AOrd.sourceMap 0 4‖ ≤ B ∧ ‖DOrd.sourceMap 0 4‖ ≤ B ∧
        ‖ACentral.sourceMap 0 4‖ ≤ B ∧ ‖DCentral.sourceMap 0 4‖ ≤ B ∧
        ‖AOrd.targetMap 4‖ ≤ B ∧ ‖DOrd.targetMap 4‖ ≤ B ∧
        ‖ACentral.targetMap 4‖ ≤ B ∧ ‖DCentral.targetMap 4‖ ≤ B ∧
        ‖nativeFibrePatch (P := C.planes) (Q := W.planes) 4 R AOrd‖ ≤ B ∧
        ‖nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 R DOrd‖ ≤ B ∧
        ‖nativeFibreMerge (P := C.planes) (Q := W.planes) 4 R AOrd‖ ≤ B ∧
        ‖nativeFibreCut (P := C.planes) (Q := W.planes) 4 R DOrd‖ ≤ B ∧
        (∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
          AOrd.toFun z (DOrd.toFun z v) + ACentral.toFun z (DCentral.toFun z v) = v) ∧
        (nativeFibrePatch (P := C.planes) (Q := W.planes) 4 R AOrd).comp
            (nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 R DOrd) +
            (ACentral.sourceMap 0 4).comp (DCentral.sourceMap 0 4) =
          ContinuousLinearMap.id ℝ (StripW1p 0 W.planes 4) ∧
        (nativeFibreMerge (P := C.planes) (Q := W.planes) 4 R AOrd).comp
            (nativeFibreCut (P := C.planes) (Q := W.planes) 4 R DOrd) +
            (ACentral.targetMap 4).comp (DCentral.targetMap 4) =
          ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) := by
  obtain ⟨BOrd, hBOrd, hOrd⟩ :=
    exists_negative_originalOrdinary_unweighted_patch_cuts
      G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
      ε hε hερ hTrace TN BN hRate hcol
  obtain ⟨BCentral, hBCentral, hCentral⟩ :=
    exists_negative_originalCentral_cutoff_maps
      Ccentral xcentral gcentral hCore hMap hEnd TN
  let B := (BOrd + BCentral) * (2 + cutoffDerivativeBound)
  have hFactor : 1 ≤ 2 + cutoffDerivativeBound := by
    linarith only [cutoffDerivativeBound_nonneg]
  have hFactorNonneg : 0 ≤ 2 + cutoffDerivativeBound := le_trans zero_le_one hFactor
  have hSumNonneg : 0 ≤ BOrd + BCentral := add_nonneg hBOrd.le hBCentral.le
  have hOrdSum : BOrd ≤ BOrd + BCentral := by linarith only [hBCentral]
  have hCentralSum : BCentral ≤ BOrd + BCentral := by linarith only [hBOrd]
  have hSum : BOrd + BCentral ≤ B := by
    change BOrd + BCentral ≤ (BOrd + BCentral) * (2 + cutoffDerivativeBound)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hFactor hSumNonneg
  have hOrdB : BOrd ≤ B := hOrdSum.trans hSum
  have hCentralB : BCentral ≤ B := hCentralSum.trans hSum
  have hOrdSourceB : BOrd * (2 + cutoffDerivativeBound) ≤ B :=
    mul_le_mul_of_nonneg_right hOrdSum hFactorNonneg
  have hCentralSourceB : BCentral * (2 + cutoffDerivativeBound) ≤ B :=
    mul_le_mul_of_nonneg_right hCentralSum hFactorNonneg
  refine ⟨B, hBOrd.trans_le hOrdB, ?_⟩
  filter_upwards [hOrd, eventually_ge_atTop (64 : ℝ)] with R hOrdR hR64
  intro hR
  let W := TN.frames R (BN.start_le.trans hR)
  let k := 64 * cutoffDerivativeBound / R
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) (by linarith)
  obtain ⟨AOrd, DOrd, hAOrd, hDOrd, hSizeOrd,
      hASOrd, hDSOrd, hATOrd, hDTOrd, hPatch, hSourceCut, hMerge, hCut, hPartOrd⟩ :=
    hOrdR hR
  obtain ⟨ACentral, DCentral, hACentral, hDCentral, hSizeCentral,
      hASCentral, hDSCentral, hATCentral, hDTCentral, hPartCentral⟩ :=
    hCentral R hR64 (BN.start_le.trans hR)
  have hPoint (z : Point) (hz : z ∈ Floer.closedStrip) (v : Fibre) :
      AOrd.toFun z (DOrd.toFun z v) + ACentral.toFun z (DCentral.toFun z v) = v := by
    rw [hPartOrd z hz v, hPartCentral z hz v, ← add_smul]
    rw [show negativeWeight R z.1 + (1 - negativeWeight R z.1) = 1 by ring, one_smul]
  obtain ⟨hSource, hTarget⟩ :=
    ordinaryCentral_completed_partition 4 C.planes Ccentral.planes W.planes R
      AOrd DOrd ACentral DCentral hPoint
  refine ⟨AOrd, DOrd, ACentral, DCentral, hAOrd, hDOrd, hACentral, hDCentral,
    ?_, hASOrd.trans hOrdSourceB, hDSOrd.trans hOrdSourceB,
    hASCentral.trans hCentralSourceB, hDSCentral.trans hCentralSourceB,
    hATOrd.trans hOrdB, hDTOrd.trans hOrdB,
    hATCentral.trans hCentralB, hDTCentral.trans hCentralB,
    hPatch.trans hOrdSourceB, hSourceCut.trans hOrdSourceB,
    hMerge.trans hOrdB, hCut.trans hOrdB, hPoint, hSource, hTarget⟩
  intro z hz
  obtain ⟨hAVOrd, hADOrd, hDVOrd, hDDOrd⟩ := hSizeOrd z hz
  obtain ⟨hAVCentral, hADCentral, hDVCentral, hDDCentral⟩ := hSizeCentral z hz
  have hOrdJet : BOrd + k * BOrd ≤ B + k * B :=
    add_le_add hOrdB (mul_le_mul_of_nonneg_left hOrdB hk)
  have hCentralJet : BCentral + k * BCentral ≤ B + k * B :=
    add_le_add hCentralB (mul_le_mul_of_nonneg_left hCentralB hk)
  exact ⟨hAVOrd.trans hOrdB, hADOrd.trans hOrdJet,
    hDVOrd.trans hOrdB, hDDOrd.trans hOrdJet,
    hAVCentral.trans hCentralB, hADCentral.trans hCentralJet,
    hDVCentral.trans hCentralB, hDDCentral.trans hCentralJet⟩

include hρ hU hKU hQ hRecover hBrec hRecovery hε hερ hTrace in
/-- The actual positive ordinary and central cuts form one bounded
two-summand partition on both completed unweighted spaces. The ordinary
coordinate is shifted by -R, and the original central state is unshifted.
All four maps are constructed from their literal readout fields. -/
theorem exists_positive_actual_twoSummand_partition
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip (family.data a) lower upper o.val output}
    (Ccentral : RetainedNativeChart (Z := Y × ((ℝ × ℝ) →L[ℝ] Y)) family δ
      lower upper lowerBrane upperBrane o.val output)
    (xcentral : StripW1p δ Ccentral.planes 4)
    (gcentral : ChartReadoutGeometry (X := Y) incl Ccentral)
    (hCore : xcentral ∈ Ccentral.tube.core)
    (hMap : Ccentral.tube.map xcentral = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BP : BreakingBoundaryTraces TP.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar (family.data a) lower upper
      P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : BP.start ≤ R,
      let W := TP.frames R (BP.start_le.trans hR)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let OrdFwd := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
      let OrdRev := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
      let CentralFwd := componentToPreglueReadout TP.coefficients gcentral W xcentral 0
      let CentralRev := preglueToComponentReadout TP.coefficients gcentral W xcentral 0
      let k := 64 * cutoffDerivativeBound / R
      ∃ AOrd : StripFibreMap (shiftedStripPlanes C.planes (-R)) W.planes,
      ∃ DOrd : StripFibreMap W.planes (shiftedStripPlanes C.planes (-R)),
      ∃ ACentral : StripFibreMap Ccentral.planes W.planes,
      ∃ DCentral : StripFibreMap W.planes Ccentral.planes,
        AOrd.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • OrdFwd z) ∧
        DOrd.toFun = (fun z ↦ positiveWeight R z.1 • OrdRev z) ∧
        ACentral.toFun = (fun z ↦ positiveCentralGuard R z.1 • CentralFwd z) ∧
        DCentral.toFun = (fun z ↦ (1 - positiveWeight R z.1) • CentralRev z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖AOrd.toFun z‖ ≤ B ∧ ‖fderiv ℝ AOrd.toFun z‖ ≤ B + k * B ∧
          ‖DOrd.toFun z‖ ≤ B ∧ ‖fderiv ℝ DOrd.toFun z‖ ≤ B + k * B ∧
          ‖ACentral.toFun z‖ ≤ B ∧ ‖fderiv ℝ ACentral.toFun z‖ ≤ B + k * B ∧
          ‖DCentral.toFun z‖ ≤ B ∧ ‖fderiv ℝ DCentral.toFun z‖ ≤ B + k * B) ∧
        ‖AOrd.sourceMap 0 4‖ ≤ B ∧ ‖DOrd.sourceMap 0 4‖ ≤ B ∧
        ‖ACentral.sourceMap 0 4‖ ≤ B ∧ ‖DCentral.sourceMap 0 4‖ ≤ B ∧
        ‖AOrd.targetMap 4‖ ≤ B ∧ ‖DOrd.targetMap 4‖ ≤ B ∧
        ‖ACentral.targetMap 4‖ ≤ B ∧ ‖DCentral.targetMap 4‖ ≤ B ∧
        ‖nativeFibrePatch (P := C.planes) (Q := W.planes) 4 (-R) AOrd‖ ≤ B ∧
        ‖nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 (-R) DOrd‖ ≤ B ∧
        ‖nativeFibreMerge (P := C.planes) (Q := W.planes) 4 (-R) AOrd‖ ≤ B ∧
        ‖nativeFibreCut (P := C.planes) (Q := W.planes) 4 (-R) DOrd‖ ≤ B ∧
        (∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
          AOrd.toFun z (DOrd.toFun z v) + ACentral.toFun z (DCentral.toFun z v) = v) ∧
        (nativeFibrePatch (P := C.planes) (Q := W.planes) 4 (-R) AOrd).comp
            (nativeFibreSourceCut (P := C.planes) (Q := W.planes) 4 (-R) DOrd) +
            (ACentral.sourceMap 0 4).comp (DCentral.sourceMap 0 4) =
          ContinuousLinearMap.id ℝ (StripW1p 0 W.planes 4) ∧
        (nativeFibreMerge (P := C.planes) (Q := W.planes) 4 (-R) AOrd).comp
            (nativeFibreCut (P := C.planes) (Q := W.planes) 4 (-R) DOrd) +
            (ACentral.targetMap 4).comp (DCentral.targetMap 4) =
          ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4) := by
  obtain ⟨BOrd, hBOrd, hOrd⟩ :=
    exists_positive_originalOrdinary_unweighted_patch_cuts
      G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
      ε hε hερ hTrace TP BP hRate hcol
  obtain ⟨BCentral, hBCentral, hCentral⟩ :=
    exists_positive_originalCentral_cutoff_maps
      Ccentral xcentral gcentral hCore hMap hEnd TP
  let B := (BOrd + BCentral) * (2 + cutoffDerivativeBound)
  have hFactor : 1 ≤ 2 + cutoffDerivativeBound := by
    linarith only [cutoffDerivativeBound_nonneg]
  have hFactorNonneg : 0 ≤ 2 + cutoffDerivativeBound := le_trans zero_le_one hFactor
  have hSumNonneg : 0 ≤ BOrd + BCentral := add_nonneg hBOrd.le hBCentral.le
  have hOrdSum : BOrd ≤ BOrd + BCentral := by linarith only [hBCentral]
  have hCentralSum : BCentral ≤ BOrd + BCentral := by linarith only [hBOrd]
  have hSum : BOrd + BCentral ≤ B := by
    change BOrd + BCentral ≤ (BOrd + BCentral) * (2 + cutoffDerivativeBound)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hFactor hSumNonneg
  have hOrdB : BOrd ≤ B := hOrdSum.trans hSum
  have hCentralB : BCentral ≤ B := hCentralSum.trans hSum
  have hOrdSourceB : BOrd * (2 + cutoffDerivativeBound) ≤ B :=
    mul_le_mul_of_nonneg_right hOrdSum hFactorNonneg
  have hCentralSourceB : BCentral * (2 + cutoffDerivativeBound) ≤ B :=
    mul_le_mul_of_nonneg_right hCentralSum hFactorNonneg
  refine ⟨B, hBOrd.trans_le hOrdB, ?_⟩
  filter_upwards [hOrd, eventually_ge_atTop (64 : ℝ)] with R hOrdR hR64
  intro hR
  let W := TP.frames R (BP.start_le.trans hR)
  let k := 64 * cutoffDerivativeBound / R
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) (by linarith)
  obtain ⟨AOrd, DOrd, hAOrd, hDOrd, hSizeOrd,
      hASOrd, hDSOrd, hATOrd, hDTOrd, hPatch, hSourceCut, hMerge, hCut, hPartOrd⟩ :=
    hOrdR hR
  obtain ⟨ACentral, DCentral, hACentral, hDCentral, hSizeCentral,
      hASCentral, hDSCentral, hATCentral, hDTCentral, hPartCentral⟩ :=
    hCentral R hR64 (BP.start_le.trans hR)
  have hPoint (z : Point) (hz : z ∈ Floer.closedStrip) (v : Fibre) :
      AOrd.toFun z (DOrd.toFun z v) + ACentral.toFun z (DCentral.toFun z v) = v := by
    rw [hPartOrd z hz v, hPartCentral z hz v, ← add_smul]
    rw [show positiveWeight R z.1 + (1 - positiveWeight R z.1) = 1 by ring, one_smul]
  obtain ⟨hSource, hTarget⟩ :=
    ordinaryCentral_completed_partition 4 C.planes Ccentral.planes W.planes (-R)
      AOrd DOrd ACentral DCentral hPoint
  refine ⟨AOrd, DOrd, ACentral, DCentral, hAOrd, hDOrd, hACentral, hDCentral,
    ?_, hASOrd.trans hOrdSourceB, hDSOrd.trans hOrdSourceB,
    hASCentral.trans hCentralSourceB, hDSCentral.trans hCentralSourceB,
    hATOrd.trans hOrdB, hDTOrd.trans hOrdB,
    hATCentral.trans hCentralB, hDTCentral.trans hCentralB,
    hPatch.trans hOrdSourceB, hSourceCut.trans hOrdSourceB,
    hMerge.trans hOrdB, hCut.trans hOrdB, hPoint, hSource, hTarget⟩
  intro z hz
  obtain ⟨hAVOrd, hADOrd, hDVOrd, hDDOrd⟩ := hSizeOrd z hz
  obtain ⟨hAVCentral, hADCentral, hDVCentral, hDDCentral⟩ := hSizeCentral z hz
  have hOrdJet : BOrd + k * BOrd ≤ B + k * B :=
    add_le_add hOrdB (mul_le_mul_of_nonneg_left hOrdB hk)
  have hCentralJet : BCentral + k * BCentral ≤ B + k * B :=
    add_le_add hCentralB (mul_le_mul_of_nonneg_left hCentralB hk)
  exact ⟨hAVOrd.trans hOrdB, hADOrd.trans hOrdJet,
    hDVOrd.trans hOrdB, hDDOrd.trans hOrdJet,
    hAVCentral.trans hCentralB, hADCentral.trans hCentralJet,
    hDVCentral.trans hCentralB, hDDCentral.trans hCentralJet⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
