module

public import JainFirst.Unconditional.NativeInteriorCharts.ClassOpen
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.Pairwise.StageBraneGeometry

/-! Genuine open class fibres for the canonical native quotient at
every original ordinary stage, including the empty stage. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8192

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
  (input output : mixedStageChord G (P.data s) s)

local notation "Geom" => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Stage.quotientHomeomorph G φ P s input output
local notation "χ" => unaryInputs Geom (none : Option (Finset E)) (some s) input

/-- Pull the exact global class back to the original native quotient
using the same canonical unary homeomorphism. -/
def stage_native_class_subspace (B : NativeInterface.RelativeClass (mixedStageLabels G)) :
    Set (Floer.StripModuli input output) :=
  {q | (Geom).moduliClass ![none,some s] χ output ((UnaryQ).symm q) = B}

/-- This is the actual class subspace, and is open at every original
stage by its two literal embedded branes and the original ambient map. -/
theorem isOpen_stage_native_class_subspace (B : NativeInterface.RelativeClass (mixedStageLabels G)) :
    IsOpen (stage_native_class_subspace G φ P s input output B) := by
  let B₀ := graphBranes G φ Floer.V2.Label.vertex
  let B₁ := nativeStageBrane s
  let : B₀.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : IsManifold B₀.model ∞ B₀.carrier := (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : B₁.model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : IsManifold B₁.model ∞ B₁.carrier := (nativeStageBrane_valid s).1
  let hJ₀ := (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1.isSmoothEmbedding
  let hJ₁ := (nativeStageBrane_valid s).2.1.isSmoothEmbedding
  have hl : mixedStageLabels G none = range B₀.embedding := (range_vertexBraneParam G φ).symm
  have hu : mixedStageLabels G (some s) = range B₁.embedding := (range_nativeStageParam s).symm
  have hL : IsCompact (mixedStageLabels G none) := hl ▸
    (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.2
  have hU : IsCompact (mixedStageLabels G (some s)) := hu ▸ (nativeStageBrane_valid s).2.2
  have hv₀ : output.val chordStart ∈ range B₀.embedding := hl ▸ output.property.1
  have hv₁ : output.val chordFinish ∈ range B₁.embedding := hu ▸ output.property.2.1
  let : Nonempty B₀.carrier := ⟨hv₀.choose⟩
  let : Nonempty B₁.carrier := ⟨hv₁.choose⟩
  let : Nonempty (Dart E → UnitSphere) := ⟨output.val chordStart⟩
  let e : SmoothEmbedding (sphereProductModel (Dart E)) 𝓘(ℝ,Dart E → Vec3) ∞
      (Dart E → UnitSphere) (Dart E → Vec3) :=
    ⟨⟨sphereProductInclusion (Dart E), (sphereProductInclusion_isImmersion (Dart E)).contMDiff⟩,
      ⟨sphereProductInclusion_isImmersion (Dart E), (sphereProductInclusion_isometry (Dart E)).isEmbedding⟩⟩
  let j₀ : SmoothEmbedding B₀.model (sphereProductModel (Dart E)) ∞ B₀.carrier (Dart E → UnitSphere) :=
    ⟨⟨B₀.embedding,hJ₀.contMDiff⟩,hJ₀⟩
  let j₁ : SmoothEmbedding B₁.model (sphereProductModel (Dart E)) ∞ B₁.carrier (Dart E → UnitSphere) :=
    ⟨⟨B₁.embedding,hJ₁.contMDiff⟩,hJ₁⟩
  obtain ⟨R,_⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding e j₀ j₁
  have hR : Nonempty (SquareNeighborhoodRetracts (Dart E → UnitSphere) (Dart E → Vec3)
      (mixedStageLabels G none) (mixedStageLabels G (some s))) := by
    rw [hl,hu]
    exact ⟨R⟩
  obtain ⟨S⟩ := hR
  exact isOpen_nativeQuotient_class_fibre (D := Geom) (a := (none : Option (Finset E))) (b := some s)
    (input := input) (output := output)
    S hL hU (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P s none (some s))
      Floer.UnaryStrip.canonicalDomain B

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.isOpen_stage_native_class_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.isOpen_stage_native_class_subspace
