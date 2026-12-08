module

public import JainFirst.Unconditional.DesignatedIndexTwoFaces.Core
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.Classwise
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeHeightTrineFibre
public import JainFirst.Pairwise.NativeHeightTorusFibre
public import JainFirst.Pairwise.TrineHeightChords

/-! Finiteness of the actual designated index-two boundary in the
original canonical local-trine unary realization. -/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedIndexTwoFaces

open Floer Floer.V2 Floer.V4 Floer.SplitProduct NativeInterface.V2 Analysis JainFirst.Pairwise
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

local notation "trineD" => NativeRetainedUnaryGeometry.Trine.geometry
local notation "trineJ" => NativeRetainedUnaryGeometry.Trine.boundaryStructure
local notation "trineμ" => NativeRetainedUnaryGeometry.Trine.boundaryMaslov
variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)

private theorem canonical_trine_lower_maslov :
    trineμ false = trineNativeBoundaryMaslov false := by
  funext B
  exact NativeRetainedUnaryGeometry.Trine.boundaryMaslov_actual false B

private theorem canonical_trine_upper_maslov :
    trineμ true = trineNativeBoundaryMaslov true := by
  funext B
  exact NativeRetainedUnaryGeometry.Trine.boundaryMaslov_actual true B

/-- All the corresponding actual positive broken and stationary Maslov-two
faces for the same selected trine pair at its original local packet.
Both label presentations evaluate the same actual full integral disc class. -/
theorem finite_trine_designated_faces
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (d : PolygonDomain 1)
    (input output : HamiltonianChord (F.data a) globalTrine globalEquators) :
    Finite (StableEnds (trineD F a)
      trineJ trineμ
      ![false,true] (unaryInputs (trineD F a) false true input) output) := by
  let D := trineD F a
  change Finite (StableEnds D trineJ
    trineμ ![false,true] (unaryInputs D false true input) output)
  have hChord : Finite (D.Generators false true) :=
    Finite.of_equiv _ (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  have hIso : ∀ x y : D.Generators false true, Finite (IsolatedStrip x y) := by
    obtain ⟨_,_,_,_,_,_,hIso,_⟩ := hPacket
    exact hIso
  have hLo : Finite (MaslovTwoEvaluationFiber
      (trineJ false)
      (trineμ false)
      ⟨output.val chordStart,output.property.1⟩) := by
    rw [canonical_trine_lower_maslov]
    exact NativeHeightTrine.finite_evaluationFiber _
  have hHi : Finite (MaslovTwoEvaluationFiber
      (trineJ true)
      (trineμ true)
      ⟨output.val chordFinish,output.property.2.1⟩) := by
    rw [canonical_trine_upper_maslov]
    exact NativeHeightTorus.finite_evaluationFiber _
  let := finite_native_positive_broken (D := D) (a := false) (b := true)
    (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true) d
    (NativeRetainedUnaryGeometry.Trine.label_closed false)
    (NativeRetainedUnaryGeometry.Trine.label_closed true) input output hChord hIso
  let := finite_native_stationary_bubbles (D := D) (a := false) (b := true)
    trineJ trineμ
    input output hLo hHi
  infer_instance

/-- The same finite faces in the actual fixed full trine relative class. -/
theorem finite_trine_designated_faces_of_class
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (d : PolygonDomain 1)
    (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators)) :
    Finite {e : StableEnds (trineD F a)
      trineJ trineμ
      ![false,true] (unaryInputs (trineD F a) false true input) output //
      stableEndClass (trineD F a)
        trineJ trineμ
        ![false,true] (unaryInputs (trineD F a) false true input) output e = B} :=
  finite_native_designated_faces_of_class (finite_trine_designated_faces F a hPacket d input output) B

end JainFirst.Unconditional.DesignatedIndexTwoFaces

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_trine_designated_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_trine_designated_faces

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_trine_designated_faces_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_trine_designated_faces_of_class
