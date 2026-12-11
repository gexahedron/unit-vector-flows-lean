module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch
public import JainFirst.Pairwise.NativeOriginalOrdinaryTranslationOrbit
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase

/-!
# The original compact physical phase on its actual patched translation

UNCOMPILED RESEARCH CANDIDATE.

The physical translation is obtained once in the supplied ordinary chart
from the original local packet and StageWeight. The original compact phase
is an input from the same retained family. The actual same-Q cutoff, the
whole-ball tube comparison, and the physical pullback supply its response;
none of those conclusions is replaced by a phase-normalization premise.

Both signs retain the literal shift and directional exponent, the original
smooth weight, and the delta-over-neck response error. One phase-norm bound
and one later threshold are fixed before every neck and actual cutoff.
The completed column norm is controlled by the actual cutoff norm, ready
for the separate uniform cutoff estimate. No final inverse is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 220000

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
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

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
  (Q : Features × Ambient → Fibre)
  (hZero : ∀ q : Square,
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0)
  (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
  (hu : u.Nonstationary) (hδ : 0 ≤ δ)
  {K : ContinuationData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane :
    ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

include hw hPacket hZero hH hu hδ in
/-- The negative compact breaking retains the original phase and chart.
Its actual translation has the full original weighted jet and lies in the
original ordinary kernel. The same-Q guarded column has the fixed phase
response with its genuine smooth-weight error, and a uniform scaled phase bound. -/
theorem exists_negative_originalCompact_physicalColumn_response
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) (P.data stage)
      G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper input i.val}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (phase : NegativeCompactPhase T)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z ↦ (v.val z).1) =ᵐ[ν]
        (fun z ↦ Real.exp (δ * |z.1|) • C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 ∧
      ∃ N : ℝ, phase.neck ≤ N ∧ 64 ≤ N ∧ ∃ B > (0 : ℝ),
        ∀ R : Ici phase.neck, N ≤ (R : ℝ) →
        let W := T.frames R (phase.start_le.trans R.property)
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (R : ℝ)
          (negativeOrdinaryAmbientDifference coordinates w u ι R)
        let M := ordinaryOffCentreToPreglueReadout G φ axes u
          T.coefficients C W (R : ℝ) ξ
        ∀ b : StripFibreMap (shiftedStripPlanes C.planes (R : ℝ)) W.planes,
          b.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • M z) →
          Real.exp (δ * (R : ℝ)) ≠ 0 ∧
          ‖Real.exp (δ * (R : ℝ)) • phase.functional hδ R‖ ≤ B ∧
          ‖physicalPatchedColumnMap v (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b‖ ≤
            (Real.exp δ * (1 + δ)) *
              (‖b.sourceMap 0 4‖ * ((1 + δ) * ‖v‖)) ∧
          ‖(Real.exp (δ * (R : ℝ)) • phase.functional hδ R).comp
                (physicalPatchedColumnMap v (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) -
              ContinuousLinearMap.id ℝ ℝ‖ ≤
            (δ / (R : ℝ)) * ∫ z, |phaseColumnDensity phase.phase.test
              (fun q ↦ (T.frames phase.neck phase.start_le).tube.frame 0
                (q - (phase.neck, 0))
                (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν := by
  obtain ⟨v, hRaw, hValue, hNonzero, hKernel⟩ :=
    exists_originalOrdinary_translation_of_originalPacket
      G φ P hw hPacket axes u C hH hu
  obtain ⟨Bpatch, _hBpatch, hPatch⟩ :=
    exists_negative_originalOrdinary_phasePatch G φ axes u C Q hZero
      (T.frames phase.neck phase.start_le).tube phase.neck
      phase.phase T.toNegativeBreakingFrames
  obtain ⟨Bsupport, _hBsupport, hSupport⟩ :=
    exists_phaseColumn_support_radius phase.phase.test
  obtain ⟨Bphase, hBphase, hPhaseBound⟩ :=
    phase.phase.test.exists_uniform_neckScaled_source_bound_isometries δ hδ
  let N := max phase.neck (max 64 (2 * max Bpatch Bsupport + 4))
  have hNneck : phase.neck ≤ N := le_max_left _ _
  have hN64 : 64 ≤ N := (le_max_left 64 _).trans (le_max_right phase.neck _)
  refine ⟨v, hRaw, hValue, hNonzero, hKernel, N, hNneck, hN64,
    Bphase, hBphase, ?_⟩
  intro R hNR
  let W := T.frames R (phase.start_le.trans R.property)
  let S := (T.frames phase.neck phase.start_le).tube
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (R : ℝ)
    (negativeOrdinaryAmbientDifference coordinates w u ι R)
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (R : ℝ) ξ
  intro b hb
  have hR64 : 64 ≤ (R : ℝ) := hN64.trans hNR
  have hRpos : 0 < (R : ℝ) := by linarith only [hR64]
  have hRlarge : 2 * max Bpatch Bsupport + 4 ≤ (R : ℝ) :=
    (le_max_right 64 _).trans ((le_max_right phase.neck _).trans hNR)
  have hPatchLarge : max 64 (2 * Bpatch + 4) ≤ (R : ℝ) := by
    apply max_le hR64
    linarith [le_max_left Bpatch Bsupport]
  have hSupportLarge : 2 * Bsupport ≤ (R : ℝ) := by
    linarith [le_max_right Bpatch Bsupport]
  have hActualPatch :
      ∀ q ∈ tsupport phase.phase.test.cutoff,
        b.toFun (q - ((R : ℝ), 0)) =
          (W.tube.frame 0 (q - ((R : ℝ), 0))).toContinuousLinearMap.comp
            (C.tube.frame 0 q).symm.toContinuousLinearMap :=
    hPatch R hPatchLarge (phase.start_le.trans R.property) b hb
  have hRadius : W.tube.radius = S.radius :=
    W.tube_radius.trans (T.frames phase.neck phase.start_le).tube_radius.symm
  have hCompare :
      ∀ q ∈ tsupport phase.phase.test.cutoff, ∀ r ∈ ball (0 : Fibre) W.tube.radius,
        S.tube (q - (phase.neck, 0), phase.comparison R r) =
          W.tube.tube (q - ((R : ℝ), 0), r) := by
    intro q hq r hr
    have hqWindow := phase.phase.test_support hq
    have hLarge := phase.width_neck.trans R.property
    simpa only [negativeEndPoint_eq_sub, NegativeCompactPhase.comparison, W, S] using
      negative_end_tube_comparison T hNatural R phase.neck
        (phase.start_le.trans R.property) phase.start_le phase.phase.anchor q
        (Ioo_subset_Icc_self phase.phase.anchor_mem.2) (Ioo_subset_Icc_self hqWindow.2)
        (componentPhaseWindow_negative_plateau hLarge phase.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau phase.width_neck phase.phase.anchor_mem).2
        (componentPhaseWindow_negative_plateau hLarge hqWindow).2
        (componentPhaseWindow_negative_plateau phase.width_neck hqWindow).2 r hr
  have hPullback : ∀ x ∈ W.tube.region,
      phase.phase.phase (shiftedPhysicalMap (R : ℝ) (W.tube.map x)) =
        phase.functional hδ R x :=
    fun x hx ↦ (phase.pullback hNatural hδ R x hx).2
  have hScalar := originalReferencePhase_negative_actualPatch_error
    S phase.phase C.tube W.tube incl hδ hRpos hSupportLarge hSupport
    (phase.comparison R) hRadius (phase.functional hδ R) hPullback b hCompare
    hActualPatch v hValue
  have hOperator :=
    norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id
      v hδ phase.phase.test (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ])
      (phase.comparison R).toContinuousLinearEquiv b
  rw [abs_of_pos hRpos] at hOperator
  have hResponse :
      ‖(Real.exp (δ * (R : ℝ)) • phase.functional hδ R).comp
            (physicalPatchedColumnMap v (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) -
          ContinuousLinearMap.id ℝ ℝ‖ ≤
        (δ / (R : ℝ)) * ∫ z, |phaseColumnDensity phase.phase.test
          (fun q ↦ S.frame 0 (q - (phase.neck, 0))
            (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν := by
    change ‖(Real.exp (δ * (R : ℝ)) •
        phase.phase.test.sourceFunctional hδ (R : ℝ)
          (phase.comparison R).toContinuousLinearEquiv).comp
        (physicalPatchedColumnMap v (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) -
        ContinuousLinearMap.id ℝ ℝ‖ ≤ _
    rw [hOperator]
    exact hScalar
  have hPhase : ‖Real.exp (δ * (R : ℝ)) • phase.functional hδ R‖ ≤ Bphase := by
    simpa only [NegativeCompactPhase.functional, OriginalReferencePhase.functional,
      abs_of_pos hRpos] using
      hPhaseBound (phase.comparison R) (R : ℝ) W.planes
  have hColumn :
      ‖physicalPatchedColumnMap v (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b‖ ≤
        (Real.exp δ * (1 + δ)) *
          (‖b.sourceMap 0 4‖ * ((1 + δ) * ‖v‖)) := by
    rw [norm_physicalPatchedColumnMap]
    simpa only [abs_neg, abs_of_nonneg hδ] using
      norm_physicalPatchedColumn_le v (R : ℝ) (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b
  exact ⟨Real.exp_ne_zero _, hPhase, hColumn, hResponse⟩

include hw hPacket hZero hH hu hδ in
/-- The positive compact breaking retains the original phase and chart.
Its actual translation has the full original weighted jet and lies in the
original ordinary kernel. The same-Q guarded column has the fixed phase
response with its genuine smooth-weight error, and a uniform scaled phase bound. -/
theorem exists_positive_originalCompact_physicalColumn_response
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) (P.data stage)
      G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper o.val output}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (phase : PositiveCompactPhase T)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z ↦ (v.val z).1) =ᵐ[ν]
        (fun z ↦ Real.exp (δ * |z.1|) • C.tube.frame 0 z
          (mfderiv IP Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 ∧
      ∃ N : ℝ, phase.neck ≤ N ∧ 64 ≤ N ∧ ∃ B > (0 : ℝ),
        ∀ R : Ici phase.neck, N ≤ (R : ℝ) →
        let W := T.frames R (phase.start_le.trans R.property)
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-(R : ℝ))
          (positiveOrdinaryAmbientDifference coordinates w u ι R)
        let M := ordinaryOffCentreToPreglueReadout G φ axes u
          T.coefficients C W (-(R : ℝ)) ξ
        ∀ b : StripFibreMap (shiftedStripPlanes C.planes (-(R : ℝ))) W.planes,
          b.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • M z) →
          Real.exp (δ * (R : ℝ)) ≠ 0 ∧
          ‖Real.exp (δ * (R : ℝ)) • phase.functional hδ R‖ ≤ B ∧
          ‖physicalPatchedColumnMap v (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ]) b‖ ≤
            (Real.exp δ * (1 + δ)) *
              (‖b.sourceMap 0 4‖ * ((1 + δ) * ‖v‖)) ∧
          ‖(Real.exp (δ * (R : ℝ)) • phase.functional hδ R).comp
                (physicalPatchedColumnMap v (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ]) b) -
              ContinuousLinearMap.id ℝ ℝ‖ ≤
            (δ / (R : ℝ)) * ∫ z, |phaseColumnDensity phase.phase.test
              (fun q ↦ (T.frames phase.neck phase.start_le).tube.frame 0
                (q - ((-phase.neck), 0))
                (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν := by
  obtain ⟨v, hRaw, hValue, hNonzero, hKernel⟩ :=
    exists_originalOrdinary_translation_of_originalPacket
      G φ P hw hPacket axes u C hH hu
  obtain ⟨Bpatch, _hBpatch, hPatch⟩ :=
    exists_positive_originalOrdinary_phasePatch G φ axes u C Q hZero
      (T.frames phase.neck phase.start_le).tube (-phase.neck)
      phase.phase T.toPositiveBreakingFrames
  obtain ⟨Bsupport, _hBsupport, hSupport⟩ :=
    exists_phaseColumn_support_radius phase.phase.test
  obtain ⟨Bphase, hBphase, hPhaseBound⟩ :=
    phase.phase.test.exists_uniform_neckScaled_source_bound_isometries δ hδ
  let N := max phase.neck (max 64 (2 * max Bpatch Bsupport + 4))
  have hNneck : phase.neck ≤ N := le_max_left _ _
  have hN64 : 64 ≤ N := (le_max_left 64 _).trans (le_max_right phase.neck _)
  refine ⟨v, hRaw, hValue, hNonzero, hKernel, N, hNneck, hN64,
    Bphase, hBphase, ?_⟩
  intro R hNR
  let W := T.frames R (phase.start_le.trans R.property)
  let S := (T.frames phase.neck phase.start_le).tube
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-(R : ℝ))
    (positiveOrdinaryAmbientDifference coordinates w u ι R)
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (-(R : ℝ)) ξ
  intro b hb
  have hR64 : 64 ≤ (R : ℝ) := hN64.trans hNR
  have hRpos : 0 < (R : ℝ) := by linarith only [hR64]
  have hRlarge : 2 * max Bpatch Bsupport + 4 ≤ (R : ℝ) :=
    (le_max_right 64 _).trans ((le_max_right phase.neck _).trans hNR)
  have hPatchLarge : max 64 (2 * Bpatch + 4) ≤ (R : ℝ) := by
    apply max_le hR64
    linarith [le_max_left Bpatch Bsupport]
  have hSupportLarge : 2 * Bsupport ≤ (R : ℝ) := by
    linarith [le_max_right Bpatch Bsupport]
  have hActualPatch :
      ∀ q ∈ tsupport phase.phase.test.cutoff,
        b.toFun (q - (-(R : ℝ), 0)) =
          (W.tube.frame 0 (q - (-(R : ℝ), 0))).toContinuousLinearMap.comp
            (C.tube.frame 0 q).symm.toContinuousLinearMap :=
    hPatch R hPatchLarge (phase.start_le.trans R.property) b hb
  have hRadius : W.tube.radius = S.radius :=
    W.tube_radius.trans (T.frames phase.neck phase.start_le).tube_radius.symm
  have hCompare :
      ∀ q ∈ tsupport phase.phase.test.cutoff, ∀ r ∈ ball (0 : Fibre) W.tube.radius,
        S.tube (q - ((-phase.neck), 0), phase.comparison R r) =
          W.tube.tube (q - (-(R : ℝ), 0), r) := by
    intro q hq r hr
    have hqWindow := phase.phase.test_support hq
    have hLarge := phase.width_neck.trans R.property
    simpa only [positiveEndPoint_eq_sub, PositiveCompactPhase.comparison, W, S] using
      positive_end_tube_comparison T hNatural R phase.neck
        (phase.start_le.trans R.property) phase.start_le phase.phase.anchor q
        (Ioo_subset_Icc_self phase.phase.anchor_mem.2) (Ioo_subset_Icc_self hqWindow.2)
        (componentPhaseWindow_positive_plateau hLarge phase.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau phase.width_neck phase.phase.anchor_mem).2
        (componentPhaseWindow_positive_plateau hLarge hqWindow).2
        (componentPhaseWindow_positive_plateau phase.width_neck hqWindow).2 r hr
  have hPullback : ∀ x ∈ W.tube.region,
      phase.phase.phase (shiftedPhysicalMap (-(R : ℝ)) (W.tube.map x)) =
        phase.functional hδ R x :=
    fun x hx ↦ (phase.pullback hNatural hδ R x hx).2
  have hScalar := originalReferencePhase_positive_actualPatch_error
    S phase.phase C.tube W.tube incl hδ hRpos hSupportLarge hSupport
    (phase.comparison R) hRadius (phase.functional hδ R) hPullback b hCompare
    hActualPatch v hValue
  have hOperator :=
    norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id
      v hδ phase.phase.test (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ])
      (phase.comparison R).toContinuousLinearEquiv b
  rw [abs_neg, abs_of_pos hRpos] at hOperator
  have hResponse :
      ‖(Real.exp (δ * (R : ℝ)) • phase.functional hδ R).comp
            (physicalPatchedColumnMap v (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ]) b) -
          ContinuousLinearMap.id ℝ ℝ‖ ≤
        (δ / (R : ℝ)) * ∫ z, |phaseColumnDensity phase.phase.test
          (fun q ↦ S.frame 0 (q - ((-phase.neck), 0))
            (mfderiv IP Iₛ (stripMap u.map) q (1, 0))) z| ∂ν := by
    change ‖(Real.exp (δ * (R : ℝ)) •
        phase.phase.test.sourceFunctional hδ (-(R : ℝ))
          (phase.comparison R).toContinuousLinearEquiv).comp
        (physicalPatchedColumnMap v (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ]) b) -
        ContinuousLinearMap.id ℝ ℝ‖ ≤ _
    rw [hOperator]
    exact hScalar
  have hPhase : ‖Real.exp (δ * (R : ℝ)) • phase.functional hδ R‖ ≤ Bphase := by
    simpa only [PositiveCompactPhase.functional, OriginalReferencePhase.functional,
      abs_neg, abs_of_pos hRpos] using
      hPhaseBound (phase.comparison R) (-(R : ℝ)) W.planes
  have hColumn :
      ‖physicalPatchedColumnMap v (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ]) b‖ ≤
        (Real.exp δ * (1 + δ)) *
          (‖b.sourceMap 0 4‖ * ((1 + δ) * ‖v‖)) := by
    rw [norm_physicalPatchedColumnMap]
    simpa only [abs_neg, abs_of_nonneg hδ] using
      norm_physicalPatchedColumn_le v (-(R : ℝ)) δ (by rw [abs_of_nonneg hδ]) b
  exact ⟨Real.exp_ne_zero _, hPhase, hColumn, hResponse⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
