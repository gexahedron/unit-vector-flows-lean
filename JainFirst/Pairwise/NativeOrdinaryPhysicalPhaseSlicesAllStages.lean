module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-! One selection of physical phases on the complete original carrier,
with one common later threshold and the existing twisted source gauges. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageRegularity
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.BaseCorrection
open NativeOrdinaryTwistedSpliceSource TrineAmbient.PhysicalPhaseSlices
open NativeBaseStage (OriginalLocalPacket)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  (hw : StageWeight G φ P δ)
  (S : AllStageTwistedSourceThreshold G φ hw)

local notation "B" => AllStageBrokenConfigurations G φ P
local notation "W" b:max => allStageRetainedFrames G φ hw b
local notation "ray" b:max R:max => neckRayInclusion G φ (W b) (S.start_mem b) R

/-- The selected tests and physical inverse charts are fixed per member
before every neck. The one common later threshold restricts them; it does
not reselect phases or any original weighted chart. -/
structure AllStagePhysicalPhaseSlices where
  member : ∀ b : B, OriginalPairPhysicalPhaseSlices (W b)
  neck : ℝ
  source_neck : S.start ≤ neck
  member_neck : ∀ b : B, (member b).neck ≤ neck

namespace AllStagePhysicalPhaseSlices

variable {G φ hw S} (C : AllStagePhysicalPhaseSlices G φ hw S)

def left_functional (b : B) (R : Ici S.start) :=
  (C.member b).left_functional (ray b R)

def right_functional (b : B) (R : Ici S.start) :=
  (C.member b).right_functional (ray b R)

/-- The slice is literally in the restored equation's source and is the
common kernel that the subsequent ordinary-stage derivative must invert. -/
def slice (b : B) (R : Ici S.start) :=
  (C.member b).slice (ray b R)

/-- The actual paired phase map to be appended to the literal centre
linearization in the downstream augmented operator. -/
def phaseMap (b : B) (R : Ici S.start) :=
  (C.member b).phaseMap (ray b R)

theorem phaseMap_ker (b : B) (R : Ici S.start) :
    (C.phaseMap b R).ker = C.slice b R := by
  ext x
  change (C.left_functional b R x,C.right_functional b R x) = 0 ↔
    C.left_functional b R x = 0 ∧ C.right_functional b R x = 0
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]

theorem phaseMap_surjective (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val) :
    Surjective (C.phaseMap b R) :=
  (C.member b).phaseMap_surjective (ray b R) ((C.member_neck b).trans hR)

theorem independent (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val) :
    LinearIndependent ℝ ![C.left_functional b R,C.right_functional b R] ∧
      IsClosed (C.slice b R : Set (StripW1p δ (literalPlanes (W b) (ray b R)) 4)) ∧
      Module.finrank ℝ (StripW1p δ (literalPlanes (W b) (ray b R)) 4 ⧸ C.slice b R) = 2 :=
  (C.member b).independent (ray b R) ((C.member_neck b).trans hR)

/-- Both exact physical phase identities hold for every state in the
original coordinate region, including all of each individual tube radius. -/
theorem left_pullback (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val)
    (x : StripW1p δ (literalPlanes (W b) (ray b R)) 4)
    (hx : x ∈ ((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.region) :
    shiftedPhysicalMap R.val (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)
        ∈ (C.member b).left_domain ∧
      (C.member b).left_phase (shiftedPhysicalMap R.val
        (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)) =
          C.left_functional b R x :=
  (C.member b).left_pullback (ray b R) ((C.member_neck b).trans hR) x hx

theorem right_pullback (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val)
    (x : StripW1p δ (literalPlanes (W b) (ray b R)) 4)
    (hx : x ∈ ((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.region) :
    shiftedPhysicalMap (-R.val) (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)
        ∈ (C.member b).right_domain ∧
      (C.member b).right_phase (shiftedPhysicalMap (-R.val)
        (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)) =
          C.right_functional b R x :=
  (C.member b).right_pullback (ray b R) ((C.member_neck b).trans hR) x hx

/-- Exact dual continuity through the same previously selected gauges.
No alternate Sobolev norm or parameter-dependent primal translation is used. -/
theorem left_dual_continuous (b : B) (a : Ici S.start) :
    Continuous (fun R : (S.weightedGauge b a).neighborhood ↦
      ((C.left_functional b R.val).comp
        (literalSourceTwist (W b) (ray b R.val)).toContinuousLinearMap).comp
        (((S.weightedGauge b a).gauge R).sourceEquiv δ hw.1.le 4).toContinuousLinearMap) := by
  have h := continuous_pulled_literalPhaseFunctional (S.weightedGauge b a)
    (C.member b).left hw.1.le (fun R ↦ (ray b R.val).val)
    (continuous_subtype_val.comp
      ((continuous_neckRayInclusion G φ (W b) (S.start_mem b)).comp continuous_subtype_val))
  refine h.congr fun R ↦ ?_
  rw [left_functional,OriginalPairPhysicalPhaseSlices.left_functional,
    literalSourceTwist,literalPhaseFunctional_comp_twist]

theorem right_dual_continuous (b : B) (a : Ici S.start) :
    Continuous (fun R : (S.weightedGauge b a).neighborhood ↦
      ((C.right_functional b R.val).comp
        (literalSourceTwist (W b) (ray b R.val)).toContinuousLinearMap).comp
        (((S.weightedGauge b a).gauge R).sourceEquiv δ hw.1.le 4).toContinuousLinearMap) := by
  have h := continuous_pulled_literalPhaseFunctional (S.weightedGauge b a)
    (C.member b).right hw.1.le (fun R ↦ -(ray b R.val).val)
    (continuous_subtype_val.comp
      ((continuous_neckRayInclusion G φ (W b) (S.start_mem b)).comp continuous_subtype_val)).neg
  refine h.congr fun R ↦ ?_
  rw [right_functional,OriginalPairPhysicalPhaseSlices.right_functional,
    literalSourceTwist,literalPhaseFunctional_comp_twist]

/-- Operator-norm continuity of the exact paired phase map pulled through
the same gauge used by the coherent correction. This is the phase block
of the downstream augmented derivative, not an inverse assertion. -/
theorem phaseMap_dual_continuous (b : B) (a : Ici S.start) :
    Continuous (fun R : (S.weightedGauge b a).neighborhood ↦
      ((C.phaseMap b R.val).comp
        (literalSourceTwist (W b) (ray b R.val)).toContinuousLinearMap).comp
        (((S.weightedGauge b a).gauge R).sourceEquiv δ hw.1.le 4).toContinuousLinearMap) := by
  have h := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    ((C.left_dual_continuous b a).prodMk (C.right_dual_continuous b a))
  exact h.congr fun R ↦ by apply ContinuousLinearMap.ext; intro x; rfl

end AllStagePhysicalPhaseSlices

/-- Finiteness is used only to enlarge the one threshold after every
phase is fixed on its original component and retained frame family. -/
theorem nonempty_allStagePhysicalPhaseSlices_of_finite
    (hfinite : Finite B) : Nonempty (AllStagePhysicalPhaseSlices G φ hw S) := by
  let C (b : B) : OriginalPairPhysicalPhaseSlices (W b) :=
    Classical.choice (nonempty_originalPairPhysicalPhaseSlices (W b) b.left.property b.right.property)
  let : Finite B := hfinite
  obtain ⟨N,hN⟩ := exists_ge_of_finite (fun b : B ↦ (C b).neck)
  exact ⟨⟨C,max S.start N,le_max_left _ _,fun b ↦ (hN b).trans (le_max_right _ _)⟩⟩

/-- The exact blueprint action for every member of the complete original
carrier, all stages including ∅, at the same original selected weight. -/
theorem nonempty_allStagePhysicalPhaseSlices
    {hε : 0 < ε} {hπ : ε < Real.pi} {rate : ℝ}
    (hpacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) :
    Nonempty (AllStagePhysicalPhaseSlices G φ hw S) :=
  nonempty_allStagePhysicalPhaseSlices_of_finite G φ hw S
    (finite_allStageBrokenConfigurations G φ hpacket P hw hreg)

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.nonempty_allStagePhysicalPhaseSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.nonempty_allStagePhysicalPhaseSlices
