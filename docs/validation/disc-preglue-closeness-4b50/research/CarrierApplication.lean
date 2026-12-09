module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.OriginalConvergence
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PaperGeometry
public import JainFirst.Unconditional.DiscNativeConvergence.Carriers
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Native.NativeDiscFacePreglueOrdinary
import all JainFirst.Native.NativeDiscFacePreglueTrineFibre
import all JainFirst.Native.NativeDiscFacePreglueFibre

/-!
# Global disc preglue closeness for the exact retained paper readings

For every ordinary stage, including the empty stage, and for the original
local trine datum, native convergence to a fixed carrier face implies
uniform closeness on the entire compactified square. The readings are
literally `stageCarrierDiscReading` and `trineCarrierDiscReading`: their
nodes and scales are not selected again. Any fixed real insertion node
is permitted; only the prescribed longitudinal recentering is applied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 NativeDiscFacePreglue
  DiscNativeConvergence DiscFaceBuildings NativeRetainedUnaryGeometry
  Pairwise Pairwise.TrineAmbient OrdinaryStage DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- The full original ordinary-stage action. Both sides of the complete
carrier and all stages, including `s = ∅`, are covered. -/
theorem stageCarrier_wholeSquare_preglue_close
    (c : OrdinaryFaceCarrier P s)
    (u : ℕ → (Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1)
    (h : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      ![none, some s] (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1 u
      (stageDiscFaceBuilding G φ P s 1 ![none, some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1
        (stageCarrierFace G φ P s c)))
    (node : ℝ) :
    Tendsto (fun n ↦ dist
      ((Stage.toStrip G φ P s c.1 c.1 (u n)).val.longitudinalShift
        ((stageCarrierDiscReading G φ P s c u h).node n - node)).map
      (ordinaryPreglue c.2.2 node
        ((stageCarrierDiscReading G φ P s c u h).scale_pos n))) atTop (𝓝 0) := by
  exact nativeWholeSquareClose_of_retainedReading
    (sphereProductForm_isSymplectic (Dart E))
    (sphereProductInclusion_isometry (Dart E))
    (sphereProductInclusion_isImmersion (Dart E))
    (graphLagrangianObligation G φ Floer.V2.Label.vertex)
    (nativeStageParam_isLagrangianEmbedding s)
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm
    (ordinaryDisc_chordInitial_discrete G φ P s)
    (fibreDisc c.2.2) (fun n ↦ Stage.toStrip G φ P s c.1 c.1 (u n))
    (stageCarrierDiscReading G φ P s c u h)
    (ordinaryFibreDisc_area_two_pi G φ P s c.2.2) node

end Ordinary

section Trine

local notation "B" => trineArcBrane
local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The full local-trine action, in the original admissible height range,
at the same supplied carrier face, marked disc, nodes and scales. -/
theorem trineCarrier_wholeSquare_preglue_close (hε : 0 < εL) (hπ : εL < Real.pi)
    (c : TrineFaceCarrier F aL)
    (u : ℕ → (Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.1)
    (h : FullConverges (Trine.geometry F aL) Trine.boundaryStructure ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.1 u
      (trineDiscFaceBuilding F aL 1 ![false, true]
        (unaryInputs (Trine.geometry F aL) false true c.1) c.1
        (trineCarrierFace F aL c)))
    (node : ℝ) :
    Tendsto (fun n ↦ dist
      ((Trine.toStrip F aL c.1 c.1 (u n)).val.longitudinalShift
        ((trineCarrierDiscReading F aL c u h).node n - node)).map
      (trineFibrePreglue c.2.2 node
        ((trineCarrierDiscReading F aL c u h).scale_pos n))) atTop (𝓝 0) := by
  exact nativeWholeSquareClose_of_retainedReading isSymplectic_trineProductForm
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true)
    (trineArcBrane_support false).symm (trineArcBrane_support true).symm
    (trineDisc_chordInitial_discrete F aL hε hπ)
    (fibreDisc c.2.2) (fun n ↦ Trine.toStrip F aL c.1 c.1 (u n))
    (trineCarrierDiscReading F aL c u h)
    (trineFibreDisc_area_two_pi F aL c.2.2) node

end Trine

end JainFirst.Unconditional.DiscCollarPreglueCloseness
