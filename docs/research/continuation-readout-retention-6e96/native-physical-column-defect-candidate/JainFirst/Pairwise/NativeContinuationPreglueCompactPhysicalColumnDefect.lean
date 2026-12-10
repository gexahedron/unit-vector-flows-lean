module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators
public import JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhysicalColumnDefect

/-!
# Equation defect of the same original compact physical phase column

UNCOMPILED RESEARCH CANDIDATE.

The existing compact-phase supplier selects the original ordinary translation
once, with its full weighted jet, nonvanishing, kernel equation and physical
phase response. The actual ordinary cutoff supplier then constructs the
same-Q patch. Its genuine completed forward commutator supplies the equation
defect through the directional multiplier and the original smooth weight.
No second translation, frame, recovery, phase or neck-dependent norm is chosen.

The original phase and clock-independent readout certificate remain explicit.
The response error and the equation error are retained separately, including
the delta-over-neck term, smooth-weight error and cutoff derivative term.
The statement does not assert an inverse or regard weighted translation as
an isometry. Its research dependencies still require compiler acceptance.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Native.StripAnalysis
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] assemblyJetProper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "IP" => 𝓘(ℝ, Point)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

/-- The actual original coefficient represents the original linearization
and has identity longitudinal slot. These are consequences of the literal
retained spatial section, not coefficient hypotheses of the caller. -/
private theorem compactPhysicalColumn_originalCoefficient
    {P : Floer.StripData (I := sphereProductModel (Dart E))
      (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G P stage}
    (axes : Dart E → Vec3) (u : Floer.Strip P i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    C.linearization = stripJetOperator δ C.planes 4 (sectionCoefficient C) ∧
      (∀ᵐ z ∂ν, ∀ v : Fibre, sectionCoefficient C z (0, v, 0) = v) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m P.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m P.complexStructure
  refine ⟨?_, ?_⟩
  · exact C.tube.spatialLinearization_eq_centreJetOperator C.background C.domain
      C.domain_open g f C.principal_smooth C.residual_smooth
  · change ∀ᵐ z ∂ν, ∀ v : Fibre,
      C.tube.spatialCentreJetCoefficient C.background C.domain C.domain_open g f
        C.principal_smooth C.residual_smooth z (0, v, 0) = v
    filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open
      g f C.principal_smooth C.residual_smooth C.background_mem] with z hz v
    simpa only [map_zero, add_zero] using hz (0, v, 0)

variable {axes₀ : Dart E → Vec3} {ε₀ : ℝ}
  {F₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes₀ F₀ aL) {δ : ℝ}
  (hw : StageWeight G φ P δ)
  {hε : 0 < ε₀} {hπ : ε₀ < Real.pi} {localRate : ℝ}
  (hPacket : OriginalLocalPacket ε₀ hε hπ localRate δ F₀ aL)
  {stage : Finset E} {i o : mixedStageChord G (P.data stage) stage}
  (axes : Dart E → Vec3) (u : Floer.Strip (P.data stage) i o)
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ) (U : Set (RoundGraphSpatialFeature E))
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ) (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Dart E → Vec3) ρ))
  (hZero : ∀ q : Square,
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0)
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
  (rTrace : ℝ) (hTracePos : 0 < rTrace) (hTraceRadius : rTrace ≤ ρ)
  (hTrace : ∀ (side : Bool) (s : ℝ) (y : Dart E → UnitSphere),
    y ∈ (mixedStageBoundaryBrane G φ stage side).support →
    let q : ChordInterval × ChordInterval :=
      (stripParameter s, if side then chordFinish else chordStart)
    ‖sphereProductInclusion (Dart E) y -
      sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < rTrace →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y -
        sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))
      ∈ C.planes side s)
  (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
  (hu : u.Nonstationary) (hδ : 0 ≤ δ)
  {K : ContinuationData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane :
    ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

include hw hPacket hρ hU hKU hQ hZero hRecover hBrec hRecovery
  hTracePos hTraceRadius hTrace hH hu hδ in
/-- The negative breaking uses the same original physical translation for
its fixed compact phase and its actual equation defect. The actual patch
is constructed from the original Q; both uniform constants precede the
accuracy and neck choices. The stated residual bound retains the full
smooth-weight and cutoff errors. -/
theorem exists_negative_originalCompact_physicalColumn_defect
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) (P.data stage)
      G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper input i.val}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (BT : BreakingBoundaryTraces T.toNegativeBreakingFrames.toBreakingFrameFamily)
    (phase : NegativeCompactPhase T)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hRate : EndpointRateSupplier (P.data stage) G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper (P.data stage)
      G.vertexConstraint (edgeStage stage)) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z ↦ (v.val z).1) =ᵐ[ν]
        (fun z ↦ Real.exp (δ * |z.1|) • C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 ∧
      ∃ B > (0 : ℝ), ∃ Bphase > (0 : ℝ),
        ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
          64 ≤ R ∧ phase.neck ≤ R ∧ BT.start ≤ R ∧
          ∀ hR : phase.neck ≤ R, ∀ hBT : BT.start ≤ R,
          let W := T.frames R (BT.start_le.trans hBT)
          let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
            (negativeOrdinaryAmbientDifference coordinates w u ι R)
          let M := ordinaryOffCentreToPreglueReadout G φ axes u
            T.coefficients C W R ξ
          let k := 64 * cutoffDerivativeBound / R
          let error := ε + (δ / (R / 4)^2) * B + k * B
          ∃ L : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
            (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
              L z j = spatialCoefficientFirstJet T.coefficients.principal
                T.coefficients.zeroth (W.background z) 0 0 j) ∧
            fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
            ∃ b : StripFibreMap (shiftedStripPlanes C.planes R) W.planes,
              b.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • M z) ∧
              ‖b.sourceMap 0 4‖ ≤ B ∧
              Real.exp (δ * R) ≠ 0 ∧
              ‖Real.exp (δ * R) • phase.functional hδ ⟨R, hR⟩‖ ≤ Bphase ∧
              ‖physicalPatchedColumnMap v R (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b‖ ≤
                (Real.exp δ * (1 + δ)) * (B * ((1 + δ) * ‖v‖)) ∧
              ‖(Real.exp (δ * R) • phase.functional hδ ⟨R, hR⟩).comp
                    (physicalPatchedColumnMap v R (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) -
                  ContinuousLinearMap.id ℝ ℝ‖ ≤
                (δ / R) * (∫ z, |phaseColumnDensity phase.phase.test
                  (fun q ↦ (T.frames phase.neck phase.start_le).tube.frame 0
                    (q - (phase.neck, 0))
                    (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν) ∧
              ‖(fderiv ℝ W.sectionMap 0).comp
                  (physicalPatchedColumnMap v R (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b)‖ ≤
                Real.exp δ * (error * ((1 + δ) * ‖v‖)) := by
  obtain ⟨v, hRaw, hValue, hNonzero, hKernel,
      Nphase, hNeck, _hPhase64, Bphase, hBphase, hPhase⟩ :=
    exists_negative_originalCompact_physicalColumn_response
      G φ P hw hPacket axes u C Q hZero hH hu hδ T phase hNatural
  obtain ⟨B, hB, hCuts⟩ := exists_negative_originalOrdinary_cutoff_commutators
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
    rTrace hTracePos hTraceRadius hTrace T.toNegativeBreakingFrames BT hδ hH hRate hcol
  obtain ⟨hCanonical, hCanonicalDs⟩ :=
    compactPhysicalColumn_originalCoefficient G φ axes u C
  have hKernelOperator : stripJetOperator δ C.planes 4 (sectionCoefficient C) v = 0 := by
    rw [← hCanonical]
    exact hKernel
  refine ⟨v, hRaw, hValue, hNonzero, hKernel, B, hB, Bphase, hBphase, ?_⟩
  intro ε hε
  filter_upwards [hCuts ε hε, eventually_ge_atTop Nphase,
    eventually_ge_atTop BT.start] with R hCutsR hNR hBR
  refine ⟨hCutsR.1, hNeck.trans hNR, hBR, ?_⟩
  intro hR hBT
  let k := 64 * cutoffDerivativeBound / R
  let error := ε + (δ / (R / 4)^2) * B + k * B
  obtain ⟨L, hL, hDerivative, hLds, b, _d, hb, _hd, _hSize,
      hbSource, _hdSource, _hbTarget, _hdTarget,
      _hPatch, _hSourceCut, _hMerge, _hCut, _hPartition, _hSymbols,
      hForward, _hReverse⟩ := hCutsR.2 hBT
  obtain ⟨hExp, hPhaseNorm, hColumn, hResponse⟩ :=
    hPhase ⟨R, hR⟩ hNR b hb
  have hRpos : 0 < R := by linarith only [hCutsR.1]
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hError : 0 ≤ error :=
    add_nonneg (add_nonneg hε.le
      (mul_nonneg (div_nonneg hδ (sq_nonneg _)) hB.le)) (mul_nonneg hk hB.le)
  have hScale : 0 ≤ (1 + δ) * ‖v‖ :=
    mul_nonneg (by linarith only [hδ]) (norm_nonneg v)
  have hGaugeScale : 0 ≤ Real.exp δ * (1 + δ) :=
    mul_nonneg (Real.exp_nonneg _) (by linarith only [hδ])
  refine ⟨L, hL, hDerivative, b, hb, hbSource, hExp, hPhaseNorm,
    hColumn.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbSource hScale) hGaugeScale), hResponse, ?_⟩
  rw [hDerivative]
  simpa only [abs_neg, abs_of_nonneg hδ] using
    norm_original_physicalPatchedColumnMap_defect_le
      L (sectionCoefficient C) hLds hCanonicalDs v hKernelOperator
      R (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b hError hForward

include hw hPacket hρ hU hKU hQ hZero hRecover hBrec hRecovery
  hTracePos hTraceRadius hTrace hH hu hδ in
/-- The positive breaking uses the same original physical translation for
its fixed compact phase and its actual equation defect. The actual patch
is constructed from the original Q; both uniform constants precede the
accuracy and neck choices. The stated residual bound retains the full
smooth-weight and cutoff errors. -/
theorem exists_positive_originalCompact_physicalColumn_defect
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) (P.data stage)
      G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper o.val output}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (BT : BreakingBoundaryTraces T.toPositiveBreakingFrames.toBreakingFrameFamily)
    (phase : PositiveCompactPhase T)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hRate : EndpointRateSupplier (P.data stage) G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper (P.data stage)
      G.vertexConstraint (edgeStage stage)) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z ↦ (v.val z).1) =ᵐ[ν]
        (fun z ↦ Real.exp (δ * |z.1|) • C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 ∧
      ∃ B > (0 : ℝ), ∃ Bphase > (0 : ℝ),
        ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
          64 ≤ R ∧ phase.neck ≤ R ∧ BT.start ≤ R ∧
          ∀ hR : phase.neck ≤ R, ∀ hBT : BT.start ≤ R,
          let W := T.frames R (BT.start_le.trans hBT)
          let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
            (positiveOrdinaryAmbientDifference coordinates w u ι R)
          let M := ordinaryOffCentreToPreglueReadout G φ axes u
            T.coefficients C W (-R) ξ
          let k := 64 * cutoffDerivativeBound / R
          let error := ε + (δ / (R / 4)^2) * B + k * B
          ∃ L : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
            (∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre,
              L z j = spatialCoefficientFirstJet T.coefficients.principal
                T.coefficients.zeroth (W.background z) 0 0 j) ∧
            fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
            ∃ b : StripFibreMap (shiftedStripPlanes C.planes (-R)) W.planes,
              b.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • M z) ∧
              ‖b.sourceMap 0 4‖ ≤ B ∧
              Real.exp (δ * R) ≠ 0 ∧
              ‖Real.exp (δ * R) • phase.functional hδ ⟨R, hR⟩‖ ≤ Bphase ∧
              ‖physicalPatchedColumnMap v (-R) δ (by rw [abs_of_nonneg hδ]) b‖ ≤
                (Real.exp δ * (1 + δ)) * (B * ((1 + δ) * ‖v‖)) ∧
              ‖(Real.exp (δ * R) • phase.functional hδ ⟨R, hR⟩).comp
                    (physicalPatchedColumnMap v (-R) δ (by rw [abs_of_nonneg hδ]) b) -
                  ContinuousLinearMap.id ℝ ℝ‖ ≤
                (δ / R) * (∫ z, |phaseColumnDensity phase.phase.test
                  (fun q ↦ (T.frames phase.neck phase.start_le).tube.frame 0
                    (q + (phase.neck, 0))
                    (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν) ∧
              ‖(fderiv ℝ W.sectionMap 0).comp
                  (physicalPatchedColumnMap v (-R) δ (by rw [abs_of_nonneg hδ]) b)‖ ≤
                Real.exp δ * (error * ((1 + δ) * ‖v‖)) := by
  obtain ⟨v, hRaw, hValue, hNonzero, hKernel,
      Nphase, hNeck, _hPhase64, Bphase, hBphase, hPhase⟩ :=
    exists_positive_originalCompact_physicalColumn_response
      G φ P hw hPacket axes u C Q hZero hH hu hδ T phase hNatural
  obtain ⟨B, hB, hCuts⟩ := exists_positive_originalOrdinary_cutoff_commutators
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover Brec hBrec hRecovery
    rTrace hTracePos hTraceRadius hTrace T.toPositiveBreakingFrames BT hδ hH hRate hcol
  obtain ⟨hCanonical, hCanonicalDs⟩ :=
    compactPhysicalColumn_originalCoefficient G φ axes u C
  have hKernelOperator : stripJetOperator δ C.planes 4 (sectionCoefficient C) v = 0 := by
    rw [← hCanonical]
    exact hKernel
  refine ⟨v, hRaw, hValue, hNonzero, hKernel, B, hB, Bphase, hBphase, ?_⟩
  intro ε hε
  filter_upwards [hCuts ε hε, eventually_ge_atTop Nphase,
    eventually_ge_atTop BT.start] with R hCutsR hNR hBR
  refine ⟨hCutsR.1, hNeck.trans hNR, hBR, ?_⟩
  intro hR hBT
  let k := 64 * cutoffDerivativeBound / R
  let error := ε + (δ / (R / 4)^2) * B + k * B
  obtain ⟨L, hL, hDerivative, hLds, b, _d, hb, _hd, _hSize,
      hbSource, _hdSource, _hbTarget, _hdTarget,
      _hPatch, _hSourceCut, _hMerge, _hCut, _hPartition, _hSymbols,
      hForward, _hReverse⟩ := hCutsR.2 hBT
  obtain ⟨hExp, hPhaseNorm, hColumn, hResponse⟩ :=
    hPhase ⟨R, hR⟩ hNR b hb
  have hRpos : 0 < R := by linarith only [hCutsR.1]
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hError : 0 ≤ error :=
    add_nonneg (add_nonneg hε.le
      (mul_nonneg (div_nonneg hδ (sq_nonneg _)) hB.le)) (mul_nonneg hk hB.le)
  have hScale : 0 ≤ (1 + δ) * ‖v‖ :=
    mul_nonneg (by linarith only [hδ]) (norm_nonneg v)
  have hGaugeScale : 0 ≤ Real.exp δ * (1 + δ) :=
    mul_nonneg (Real.exp_nonneg _) (by linarith only [hδ])
  refine ⟨L, hL, hDerivative, b, hb, hbSource, hExp, hPhaseNorm,
    hColumn.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbSource hScale) hGaugeScale), hResponse, ?_⟩
  rw [hDerivative]
  simpa only [abs_neg, abs_of_nonneg hδ] using
    norm_original_physicalPatchedColumnMap_defect_le
      L (sectionCoefficient C) hLds hCanonicalDs v hKernelOperator
      (-R) δ (by rw [abs_of_nonneg hδ]) b hError hForward

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
