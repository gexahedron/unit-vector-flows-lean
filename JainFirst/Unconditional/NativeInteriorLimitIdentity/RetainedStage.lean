module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.Equivalence
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedEnergy
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessBodyMass
public import JainFirst.Pairwise.NativeSelectedStageProfileMatching
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-! The interior identification for the literal original ordinary
family, with both original boundary branes and all original chords.
The base stage is included; there is no proper-stage premise. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 NativeInterface.V2 Analysis JainFirst.Pairwise
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

open NativeRetainedUnaryGeometry.Stage in
/-- Both convergence directions hold for the actual one-level building
of any ordinary stage in the same retained family. -/
theorem stage_oneLevelFullConverges_iff_moduli_tendsto
    (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (input output : mixedStageChord G (P.data s) s)
    (u : ℕ → (geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output)
    (v : (geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output) :
    FullConverges (geometry G φ P s) boundaryStructure ![none,some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output u
      (Quotient.mk _ (stripChainBuilding (geometry G φ P s) boundaryStructure
        (componentStable G φ P s) (a := none) (b := some s) (N := 0) ![output,input]
        (singleLevel (a := none) (b := some s) v))) ↔
    Tendsto (fun n ↦ moduliPoint (geometry G φ P s) ![none,some s]
        (unaryInputs (geometry G φ P s) none (some s) input) output (u n)) atTop
      (𝓝 (moduliPoint (geometry G φ P s) ![none,some s]
        (unaryInputs (geometry G φ P s) none (some s) input) output v)) := by
  let B := graphBranes G φ Floer.V2.Label.vertex
  let S := nativeStageBrane s
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace B.carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold B.model ∞ B.carrier := (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : S.model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace S.carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold S.model ∞ S.carrier := (nativeStageBrane_valid s).1
  exact oneLevelFullConverges_iff_native_quotient_tendsto
    (D := geometry G φ P s) (J := boundaryStructure) (a := none) (b := some s)
    (input := input) (output := output)
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    (sphereProductForm_isSymplectic (Dart E))
    (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).2.1 (nativeStageBrane_valid s).2.1
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm
    (ordinaryStage_chordInitial_discrete G φ P s)
    (fun w z ↦ NativeOrdinarySliceCoverage.tendsto_ordinary_compactBodyMass_of_values G φ w z)
    (retained_stage_energy_eq_of_class_eq G φ P s)
    (twoPointCharts_sphereProduct (Dart E)) (componentStable G φ P s)
    (markedStripData G φ P s none (some s)) u v (Or.inl (by simp))

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.stage_oneLevelFullConverges_iff_moduli_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.stage_oneLevelFullConverges_iff_moduli_tendsto
