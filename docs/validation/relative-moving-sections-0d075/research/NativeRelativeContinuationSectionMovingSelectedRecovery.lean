module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingRegularity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNativeRecovery

/-!
# Research draft: native recovery on the original retained moving family

This source is outside the active implementation manifest and has not been
compiled. It composes the exact G/F/Ψ/L attachment with completed-zero
regularity and native finite-energy recovery. The positive original weight
comes from the retained spectral certificate at the already existing whole
input chord; no new weight or chord is selected.

The result concerns the same regional completed zero and its literal moved
physical map. Native-to-weighted coverage and the local zero homeomorphism
remain separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingSelectedRecoveryTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingSelectedRecoveryTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

variable {forward : Bool}
  (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
  (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
  (bplus bminus : Λ) (p₀ : Parameter)
  {input output : HamiltonianChord Datum
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge hRef Up hUp WB a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {δ : ℝ}
  (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
  {Ψ : StripW1p δ C.planes 4 × Parameter → StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  {L : StripW1p δ C.planes 4 →L[ℝ] StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  (A : RetainedMovingSectionCoefficients hQ W s p b Kplus Kminus bplus bminus p₀ u C Ψ L)

/-- The exact section equality in the retained G/F/Ψ/L attachment gives
the original core-zero equivalence, with its entire parameter dependence. -/
theorem RetainedMovingSectionCoefficients.core_zero_iff_nativeEquation
    {v : StripW1p δ C.planes 4} (hv : v ∈ C.tube.core)
    (q : Parameter) (hq : q ∈ movingNeckNeighborhood p₀.1) :
    Ψ (v, q) = 0 ↔ ∀ z ∈ Floer.openStrip,
      continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
        ((relativeMovingTube WB forward C.tube p₀.1 q.1).map v) z = 0 := by
  have hFreeze := moving_coefficient_freeze WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ C.background A.zeroth A.zeroth_native
  have hMap : (C.tube.postcomposeContinuationGauge
      (relativeContinuationTubeGauge WB forward p₀.1 p₀.1)).map 0 = u.map := by
    change (relativeMovingTube WB forward C.tube p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact C.map_zero
  rw [A.section_eq]
  exact C.tube.nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation
    (fun r : Parameter ↦ translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
    p₀ (fun r : Parameter ↦ relativeContinuationTubeGauge WB forward p₀.1 r.1)
    u hMap C.background C.backgroundDomain C.backgroundDomain_open A.principal A.zeroth
    A.principal_smooth A.zeroth_smooth C.background_mem
    (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
    A.principal_native A.zeroth_native (|p₀.1| + 3) hFreeze hv q hq

/-- Every completed zero in the original selected moving chart is a
native finite-energy continuation strip with its literal physical map.
The original endpoint certificates discharge weight positivity and full
end jets; no smoothness, energy or equation for the moved centre is assumed. -/
theorem RetainedMovingSectionCoefficients.native_of_completed_zero
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    {v : StripW1p δ C.planes 4} (hv : v ∈ C.tube.region)
    (q : Parameter) (hq : q ∈ movingNeckNeighborhood p₀.1) (hZero : Ψ (v, q) = 0) :
    ∃ w : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
      (lowerTrack G edge hRef Up hUp WB a forward q.1)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
      w.map = (relativeMovingTube WB forward C.tube p₀.1 q.1).map v := by
  have hδ : 0 < δ := by
    cases forward with
    | true =>
      let hprofile : ContDiff ℝ ∞ (WB).outgoingProfile :=
        contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
      let L₀ := lowerBrane G φ edge P₀ hprofile
      have hBase : NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a true chordStart = L₀.support := by
        simpa only [ite_true] using Kplus.lower_negative_collar chordStart (Or.inl rfl)
      let input' : HamiltonianChord Datum L₀.support (upperBrane edge hR s).support :=
        ⟨input.val, hBase ▸ input.property.1, input.property.2.1,
          input.property.2.2.1, input.property.2.2.2⟩
      obtain ⟨_, hWeight, _⟩ := (outgoing p b input').1
      exact hWeight.1
    | false =>
      let hprofile : ContDiff ℝ ∞ (WB).incomingProfile :=
        contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
      let L₀ := lowerBrane G φ edge P₀ hprofile
      have hBase : NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a false chordStart = L₀.support := by
        simpa only [Bool.false_eq_true, ite_false] using
          Kplus.lower_negative_collar chordStart (Or.inl rfl)
      let input' : HamiltonianChord Datum L₀.support (upperBrane edge hR s).support :=
        ⟨input.val, hBase ▸ input.property.1, input.property.2.1,
          input.property.2.2.1, input.property.2.2.2⟩
      obtain ⟨_, hWeight, _⟩ := (incoming p b input').1
      exact hWeight.1
  have hEnd := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus p₀.1 p₀.2 u
  have hCoreZero : ∀ w ∈ C.tube.core, ∀ r ∈ movingNeckNeighborhood p₀.1,
      Ψ (w, r) = 0 ↔ ∀ z ∈ Floer.openStrip,
        continuationNativeResidual
          (translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
          ((relativeMovingTube WB forward C.tube p₀.1 r.1).map w) z = 0 := by
    intro w hw r hr
    exact RetainedMovingSectionCoefficients.core_zero_iff_nativeEquation
      hQ W s p b Kplus Kminus bplus bminus p₀ u C A hw r hr
  have hSmooth := RetainedMovingSectionCoefficients.completed_zero_smooth_closedStrip
    hQ W s p b Kplus Kminus bplus bminus p₀ u C A hδ.le hv q hq hZero
  exact MovingReferenceReadout.native_of_completed_zero WB forward C
    Kplus.family Kminus.family bplus bminus Ψ hCoreZero hδ hEnd
    input.property.2.2.1 output.property.2.2.1 hv q hq hZero hSmooth

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
