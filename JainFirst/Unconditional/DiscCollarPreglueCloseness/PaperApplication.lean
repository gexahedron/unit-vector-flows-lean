module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.OriginalConvergence
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PaperGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Native.NativeDiscFacePreglueOrdinary
import all JainFirst.Native.NativeDiscFacePreglueTrineFibre
import all JainFirst.Native.NativeDiscFacePreglueFibre

/-!
# Global disc preglue closeness for every supplied original paper reading

For every ordinary stage, including the empty stage, and for the original
local trine datum, a supplied strip-level reading at a fixed original
marked fibre disc implies uniform closeness on the entire compactified
square. The supplied reading's nodes, scales and native strip sequence
are used literally. This applies to the already retained carrier reading
and to any separately supplied normalized reading, without selecting
nodes, scales, representatives or a subsequence again.

The original action starts with strip-level convergence. Constructing that
reading from native FullConverges is its already formalized prerequisite
`collar-coverage--disc-native-convergence`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 NativeDiscFacePreglue
  DiscNativeConvergence _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
  OrdinaryStage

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

/-- The original strip-level action for every full ordinary chord, both
sides and every fibre element, including `s = ∅`. All geometric premises
are discharged for the original stage. The conclusion uses the supplied
reading, hence also the retained carrier reading without any reselection. -/
theorem ordinaryWholeSquareClose_of_suppliedReading
    {x : mixedStageChord G (P.data s) s} {upper : Bool}
    (a : OrdinaryFaceFibre G φ P s x upper)
    (w : ℕ → {v : Strip (P.data s) x x // v.Nonstationary})
    (reading : StripDiscReading (sphereProductModel (Dart E)) x upper
      (fun ζ ↦ (fibreDisc a).disc (((fibreDisc a).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) w)
    (node : ℝ) :
    Tendsto (fun n ↦ dist
      ((w n).val.longitudinalShift (reading.node n - node)).map
      (ordinaryPreglue a node (reading.scale_pos n))) atTop (𝓝 0) := by
  letI : (graphBranes G φ Floer.V2.Label.vertex).model.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  letI : IsManifold (graphBranes G φ Floer.V2.Label.vertex).model ∞
      (graphBranes G φ Floer.V2.Label.vertex).carrier :=
    (Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex).1
  letI : CompactSpace (graphBranes G φ Floer.V2.Label.vertex).carrier :=
    inferInstanceAs (CompactSpace (V → TrineLevel))
  exact nativeWholeSquareClose_of_retainedReading
    (sphereProductForm_isSymplectic (Dart E))
    (sphereProductInclusion_isometry (Dart E))
    (sphereProductInclusion_isImmersion (Dart E))
    (graphLagrangianObligation G φ Floer.V2.Label.vertex)
    (nativeStageParam_isLagrangianEmbedding s)
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm
    (ordinaryDisc_chordInitial_discrete G φ P s)
    (fibreDisc a) w reading
    (ordinaryFibreDisc_area_two_pi G φ P s a) node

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

/-- The original strip-level action for the local trine datum, in its
original admissible height range, for every full chord, side and original
fibre element, with the supplied reading's original sequence and scales. -/
theorem trineWholeSquareClose_of_suppliedReading (hε : 0 < εL) (hπ : εL < Real.pi)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {upper : Bool}
    (a : TrineFaceFibre F aL x upper)
    (w : ℕ → {v : Strip (F.data aL) x x // v.Nonstationary})
    (reading : StripDiscReading
      (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) x upper
      (fun ζ ↦ (fibreDisc a).disc (((fibreDisc a).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) w)
    (node : ℝ) :
    Tendsto (fun n ↦ dist
      ((w n).val.longitudinalShift (reading.node n - node)).map
      (trineFibrePreglue a node (reading.scale_pos n))) atTop (𝓝 0) := by
  exact nativeWholeSquareClose_of_retainedReading isSymplectic_trineProductForm
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true)
    (trineArcBrane_support false).symm (trineArcBrane_support true).symm
    (trineDisc_chordInitial_discrete F aL hε hπ)
    (fibreDisc a) w reading
    (trineFibreDisc_area_two_pi F aL a) node

end Trine

end JainFirst.Unconditional.DiscCollarPreglueCloseness
