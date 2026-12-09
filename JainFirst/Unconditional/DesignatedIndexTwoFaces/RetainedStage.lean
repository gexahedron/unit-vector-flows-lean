module

public import JainFirst.Unconditional.DesignatedIndexTwoFaces.Core
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.Classwise
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages
public import JainFirst.Pairwise.GraphVertexNativeMaslov
public import JainFirst.Pairwise.GraphStageNativeFibre

/-! Finiteness of the actual designated index-two boundary in the
canonical retained ordinary unary realization, on its original global
labels and full relative-class group. -/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedIndexTwoFaces

open Floer Floer.V2 Floer.V4 Floer.SplitProduct NativeInterface.V2 Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeSelectedStageCompactness
  JainFirst.Pairwise.GraphCoefficients JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

local notation "stageD" => NativeRetainedUnaryGeometry.Stage.geometry
local notation "stageJ" => NativeRetainedUnaryGeometry.Stage.boundaryStructure
local notation "stageμ" => NativeRetainedUnaryGeometry.Stage.boundaryMaslov

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

/-- The complete native designated face carrier in each originally selected
ordinary fixed-ended fibre is finite. Both actual isolated quotient factors
run over every middle chord. The two complete original determinant-evaluation
fibres stay on their original global labels; the canonical boundary structures
are the original round frozen time slices. The protected base stage is included. -/
theorem finite_stage_designated_faces
    (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (d : PolygonDomain 1) (input output : mixedStageChord G (P.data s) s) :
    Finite (StableEnds (stageD G φ P s) stageJ (stageμ G φ)
      ![none,some s] (unaryInputs (stageD G φ P s) none (some s) input) output) := by
  let D := stageD G φ P s
  change Finite (StableEnds D stageJ (stageμ G φ)
    ![none,some s] (unaryInputs D none (some s) input) output)
  have hChord : Finite (D.Generators none (some s)) :=
    chordFiniteness G φ axes F aL P s
  have hIso : ∀ x y : D.Generators none (some s), Finite (IsolatedStrip x y) :=
    originalPacket_retainedRegular_allStage_isolated_finite G φ P hw hRegular hPacket s
  let := finite_native_positive_broken (D := D) (a := none) (b := some s)
    (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P s none (some s)) d
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ none) (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some s))
    input output hChord hIso
  let := finite_native_stationary_bubbles (D := D) (a := none) (b := some s)
    stageJ (stageμ G φ) input output
    (graphVertexNativeMaslovTwoFibre_finite G φ ⟨output.val chordStart,output.property.1⟩)
    (NativeGraphStage.maslovTwoFibre_finite G φ s ⟨output.val chordFinish,output.property.2.1⟩)
  infer_instance

/-- Finiteness on the actual original full signed class of the selected stage. -/
theorem finite_stage_designated_faces_of_class
    (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (d : PolygonDomain 1) (input output : mixedStageChord G (P.data s) s)
    (B : NativeInterface.RelativeClass (mixedStageLabels G)) :
    Finite {e : StableEnds (stageD G φ P s) stageJ (stageμ G φ)
      ![none,some s] (unaryInputs (stageD G φ P s) none (some s) input) output //
      stableEndClass (stageD G φ P s) stageJ (stageμ G φ)
        ![none,some s] (unaryInputs (stageD G φ P s) none (some s) input) output e = B} :=
  finite_native_designated_faces_of_class
    (finite_stage_designated_faces G φ P s hw hRegular hPacket d input output) B

end JainFirst.Unconditional.DesignatedIndexTwoFaces

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_stage_designated_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_stage_designated_faces

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_stage_designated_faces_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_stage_designated_faces_of_class
