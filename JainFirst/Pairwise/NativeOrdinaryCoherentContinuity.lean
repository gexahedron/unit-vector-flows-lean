module

public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues
public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceConsumers
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# Continuity of the literal full-square ordinary correction maps

Continuous coordinates in the original twisted fixed source give continuous
physical maps of the same original regional states.  The conclusion concerns
the entire compactified square.  The pointwise offset equation, zero, inverse,
radius and weight are unchanged.  Applying the result to `readCorrection`
retains exactly `PairCorrectionFamily.nativeStrip` and its full ordered chords.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentContinuity

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Recovery (PairCorrectionFamily StageCorrectionFamily)
open NativeOrdinaryTwistedSpliceSource TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (a : NeckRay W)
  (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "X" => StripW1p δ (twistedPlanes W a) 4
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

/-- Pure geometry: fixed-source continuous regional states have their same
literal original restored maps continuous in the compact-open topology. -/
theorem continuous_physicalMap_of_fixedSource
    (hW : NeckContinuousFrames W)
    {K : Type*} [TopologicalSpace K]
    (parameter : K → A.neighborhood) (hParameter : Continuous parameter)
    (x : K → X) (hx : Continuous x)
    (hRegion : ∀ k, intoLiteral W a A (parameter k) (x k) ∈
      (B (parameter k).val).nativeChart.region) :
    Continuous (fun k ↦ (B (parameter k).val).nativeChart.map
      (intoLiteral W a A (parameter k) (x k))) := by
  have hValues := continuous_twistedCompactValues W a A parameter hParameter x hx hRegion
  have hEval : Continuous (fun p : K × Square ↦
      twistedCompactValues W (parameter p.1).val
        (intoLiteral W a A (parameter p.1) (x p.1)) p.2) :=
    continuous_eval.comp ((hValues.comp continuous_fst).prodMk continuous_snd)
  have hPhysical : Continuous (fun p : K × Square ↦
      (B (parameter p.1).val).coefficientSection.tube.compactTube
        (p.2, cornerTwist (T (parameter p.1).val)
          (twistedCompactValues W (parameter p.1).val
            (intoLiteral W a A (parameter p.1) (x p.1)) p.2))) :=
    (continuous_twisted_compactTube φ W hW).comp
      (((continuous_subtype_val.comp hParameter).comp continuous_fst).prodMk
        (continuous_snd.prodMk hEval))
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine hPhysical.congr fun p ↦ ?_
  simp only [twistedCompactValues, ContinuousMap.coe_mk,
    LinearIsometryEquiv.apply_symm_apply]
  simp only [literalCoefficientState, stripPlanesCongr,
    literalPlanes, RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

/-- The exact correction family is read through the given original gauge.
Its recovery uses precisely the same regional zero and physical map. -/
theorem continuous_pairNativeStrip_map_of_fixedSource
    (hW : NeckContinuousFrames W) (C : PairCorrectionFamily W)
    {K : Type*} [TopologicalSpace K]
    (parameter : K → A.neighborhood) (hParameter : Continuous parameter)
    (hNeck : ∀ k, C.threshold ≤ (parameter k).val.val)
    (hCoordinates : Continuous (fun k ↦ readCorrection W a A C (parameter k) (hNeck k))) :
    Continuous (fun k ↦ (C.nativeStrip (parameter k).val.val (hNeck k)).map) := by
  have h := continuous_physicalMap_of_fixedSource φ W a A hW parameter hParameter
    (fun k ↦ readCorrection W a A C (parameter k) (hNeck k)) hCoordinates
    (fun k ↦ by
      simpa only [readCorrection, ContinuousLinearEquiv.apply_symm_apply] using
        C.correction_mem_region (parameter k).val.val (hNeck k))
  exact h.congr fun k ↦ map_readCorrection W a A C (parameter k) (hNeck k)

end JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
