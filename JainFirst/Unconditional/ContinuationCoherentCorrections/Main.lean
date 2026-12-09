module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.EquationCarrier
public import JainFirst.Unconditional.ContinuationCoherentCorrections.CoherentFamily

/-!
# One coherent family on the complete original paper breaking carrier

The equation predecessor's continuous retained frames are used literally.
The carrier input is the full supplied finite set of once-selected allowed
original representatives. Residual and nonlinear estimates are discharged
from their original theorems; no supplied zeros or continuity of inverses
are assumed. The original physical phases and their sliced inverses remain
the preceding inverse action's inputs.

The result constructs one finite correction family, one final neck above
all original phase necks, and actual local original gauges in which the
same selected corrections are continuous at every later neck. Restriction
to the final ray preserves the corrections and all inverse data literally.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

local instance coherentPaperTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance coherentPaperTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
  (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)

local notation "hδ" => hWeight.1.1.1.le
local notation "T" => continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ

variable (allowed : Set (AllPaperBreakingIndex hQ W ordinaryAxes F aL δ T))

local notation "B" => selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T
  (fun b : allowed ↦ b.val)
local notation "TT" => (fun i : allowed ↦ (B i).frames)

/-- The actual original-paper producer. All nine cases, both signs and
both moving directions share the same fixed finite-carrier construction.
The common final neck is chosen before the breaking and base neck. Each
local gauge and neighbourhood is obtained from the original predecessors,
and the output states are exactly the originally constructed states. -/
theorem exists_paperCoherentCorrections (hfinite : allowed.Finite)
    {endData : ∀ i : allowed, StripData (B i).form}
    {L₀ L₁ : ∀ i : allowed, Set (B i).M}
    {x y : ∀ i : allowed, HamiltonianChord (endData i) (L₀ i) (L₁ i)}
    {u : ∀ i : allowed, Strip (endData i) (x i) (y i)}
    {shift : ∀ i : allowed, ℝ → ℝ}
    (Φ : ∀ i : allowed, OriginalPhysicalPhaseSlice (u i)
      (fun q : Ici (B i).frames.start ↦ ((B i).frames.frames q.val q.property).tube)
      (shift i) hδ)
    (A : ∀ i : allowed, FramedSliceInverse (B i).frames (physicalPhaseExtension (Φ i))) :
    ∃ S : FiniteFramedCorrections TT (fun i ↦ physicalPhaseExtension (Φ i)) A hδ,
      ∃ (N : ℝ) (hN : S.family.threshold ≤ N) (hPhaseNeck : ∀ i, (Φ i).neck ≤ N),
        let S' := S.later hN
        (∀ (i : allowed) (R : ℝ) (hR : N ≤ R),
          S'.correctionAt i R hR = S.correctionAt i R (hN.trans hR)) ∧
        ∀ (i : allowed) (a : Ici N),
          ∃ G : ContinuousWeightedSourceGaugeFamily
            (fun q : Ici (B i).frames.start ↦ ((B i).frames.frames q.val q.property).planes)
            (neckRayInclusion ((Φ i).start_le.trans (hPhaseNeck i)) a),
            HasLocalGaugeNativeC1
              (fun q : Ici (B i).frames.start ↦ (B i).frames.frames q.val q.property) G hδ ∧
            ∃ (V : PhysicalPhaseGaugeNeighborhood (Φ i)
                (a := neckRayInclusion (hPhaseNeck i) a) G)
              (p₀ : V.laterDomain N),
              V.originalInclusion N p₀ =
                (⟨neckRayInclusion ((Φ i).start_le.trans (hPhaseNeck i)) a,
                  G.base_mem⟩ : G.neighborhood) ∧
              Continuous (fun p : V.laterDomain N ↦
                ((G.gauge (V.originalInclusion N p)).sourceEquiv δ hδ 4).symm
                  (S'.correctionAt i (V.originalInclusion N p).val.val
                    (V.originalInclusion_neck_ge N p))) := by
  letI : Fintype allowed := hfinite.fintype
  obtain ⟨S⟩ := nonempty_wholePaperCarrierCorrections hQ W ordinaryAxes F aL hWeight
    T allowed hfinite (fun i ↦ physicalPhaseExtension (Φ i)) A
  refine ⟨S, ?_⟩
  exact S.exists_original_coherent_family Φ
    (fun i ↦ continuousPaperOriginalFrames_equationGauges hQ W ordinaryAxes F aL hδ
      (fun b : allowed ↦ b.val) i)

end Paper

end JainFirst.Unconditional.ContinuationCoherentCorrections
