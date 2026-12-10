module

public import JainFirst.Unconditional.DiscRawFullConvergence.SameMap
public import JainFirst.Unconditional.DiscRawFullConvergence.EnergyClass
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
import all JainFirst.Unconditional.DiscFaceBuildings.Face

/-!
# The same original face, node, mark, full labelled class and disc area

The two Boolean sides are retained explicitly, even if their branes happen
to agree. The ordinary construction includes every stage, including the
empty stage. The local trine construction uses the unchanged local datum.
-/

@[expose] public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open Floer Floer.UnaryStrip Floer.V4 NativeInterface.V2 DiscFaceBuildings Extraction
open NativeDiscFacePreglue DiscNonlinear.TrineFace OrdinaryStage
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The original attaching node in physical complex strip coordinates. -/
def originalNode (side : Bool) (node : ℝ) : ℂ :=
  (node : ℂ) + (DiscFaceBuildings.sideTime side : ℂ) * Complex.I

/-- The same original node read in the supplied marked unary domain. -/
def originalNodeFlag (d : PolygonDomain 1) (side : Bool) (node : ℝ) : ℂ :=
  unaryFullStripChart d (node, DiscFaceBuildings.sideTime side)

theorem originalNodeFlag_mem_side (d : PolygonDomain 1) (side : Bool) (node : ℝ) :
    originalNodeFlag d side node ∈ d.side (DiscFaceBuildings.sideIndex side) := by
  cases side
  · exact (unaryFullStripChart_sides d node).1
  · exact (unaryFullStripChart_sides d node).2

/-- The source-coordinate conversion preserves the literal original node. -/
theorem stripCoordC_originalNodeFlag (d : PolygonDomain 1) (side : Bool) (node : ℝ) :
    stripCoordC d (originalNodeFlag d side node) = originalNode side node := by
  have hp : (node, DiscFaceBuildings.sideTime side) ∈ Floer.closedStrip := by
    cases side <;> simp [Floer.closedStrip, DiscFaceBuildings.sideTime]
  simp only [stripCoordC, originalNodeFlag, unaryStripCoordinate_chart d hp, originalNode]

/-- The sign in the witness-free readout is exactly the original insertion
coordinate: lower side `+`, upper side `-`. -/
theorem originalRescaling_eq (side : Bool) (node ε : ℝ) (ζ : ℂ) :
    Complex.equivRealProdCLM
      (originalNode side node - ((2 * DiscFaceBuildings.sideTime side - 1 : ℝ) : ℂ) *
        (ε : ℂ) * ζ) = NativeDiscFacePreglue.rescaledPoint side node ε ζ := by
  cases side <;> ext <;>
    simp [originalNode, DiscFaceBuildings.sideTime, NativeDiscFacePreglue.rescaledPoint,
      Complex.equivRealProdCLM_apply] <;> norm_num

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {side : Bool}

/-- The original face fibre in the complete native stationary-bubble
carrier. The side case only records its existing boundary label. -/
def ordinaryStationaryFace (a : OrdinaryFaceFibre G φ P s x side) :
    Floer.V2.StationaryBubbleAt (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))
      (NativeRetainedUnaryGeometry.Stage.boundaryMaslov G φ) none (some s) x x := by
  cases side
  · exact bubbleOfData rfl (.inl a)
  · exact bubbleOfData rfl (.inr a)

theorem ordinaryStationaryFace_upper (a : OrdinaryFaceFibre G φ P s x side) :
    faceUpper (ordinaryStationaryFace G φ P a) = side := by
  cases side <;> rfl

theorem ordinaryStationaryFace_node_mem (a : OrdinaryFaceFibre G φ P s x side)
    (d : PolygonDomain 1) (node : ℝ) :
    originalNodeFlag d side node ∈
      d.side (faceSideIndex (ordinaryStationaryFace G φ P a)) := by
  change originalNodeFlag d side node ∈
    d.side (DiscFaceBuildings.sideIndex (faceUpper (ordinaryStationaryFace G φ P a)))
  rw [ordinaryStationaryFace_upper]
  exact originalNodeFlag_mem_side d side node

/-- The chosen normalized representative reads the same original marked
disc, including its possibly nontrivial mark. -/
theorem ordinaryStationaryFace_markedReadout
    (a : OrdinaryFaceFibre G φ P s x side) (ζ : ℂ) :
    faceHalfPlaneMap (ordinaryStationaryFace G φ P a)
      (faceRepOut (ordinaryStationaryFace G φ P a)) ζ =
      (fibreRepresentative a).map.val
        (((fibreRepresentative a).mark 0 : ℂ) * ((ζ - Complex.I) / (ζ + Complex.I))) := by
  cases side <;> rfl

/-- The original Maslov-two class fixes the physical area of every
normalized representative of the same face. No new area premise is used. -/
theorem ordinaryStationaryFace_area (a : OrdinaryFaceFibre G φ P s x side)
    (v : FaceRep (ordinaryStationaryFace G φ P a)) :
    v.val.map.val.area (sphereProductForm (Dart E)) = 2 * Real.pi := by
  cases side
  · apply (GraphCoefficients.graphVertexDisc_area_eq_two_pi_iff G φ v.val.map.val).2
    rw [v.val.class_eq]
    exact a.1.property
  · apply (NativeGraphStage.disc_maslov_two_iff_area_two_pi G φ s v.val.map.val).1
    rw [v.val.class_eq]
    exact a.1.property

/-- The original strip-class addition becomes exactly the full native
labelled class of the assigned face, retaining both physical sides. -/
theorem ordinaryStationaryFace_class (a : OrdinaryFaceFibre G φ P s x side)
    (g : Strip (P.data s) x x)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) x).polygonClass +
      PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (stripLabels G.vertexConstraint (edgeStage s)) side (ordinaryFaceDiscClass G φ P a)) :
    stripClassWithLabels (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      none (some s) g =
      PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere)) (mixedStageLabels G)
        (faceFibre (ordinaryStationaryFace G φ P a)).1
        (faceFibre (ordinaryStationaryFace G φ P a)).2.2.1.val := by
  rw [chordStationaryStrip_polygonClass_zero, zero_add] at hg
  rw [← NativeRetainedUnaryGeometry.Stage.class_transport G φ P s g, hg]
  cases side
  · exact mixedStagePairClassMap_disc_lower G s a.1.val
  · exact mixedStagePairClassMap_disc_upper G s a.1.val

end Ordinary

section Trine

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}

/-- The same local-S face, with its original Boolean boundary label. -/
def trineStationaryFace (a : TrineFaceFibre F aL x side) :
    Floer.V2.StationaryBubbleAt (NativeRetainedUnaryGeometry.Trine.geometry F aL)
      NativeRetainedUnaryGeometry.Trine.boundaryStructure
      NativeRetainedUnaryGeometry.Trine.boundaryMaslov false true x x := by
  cases side
  · exact bubbleOfData rfl (.inl a)
  · exact bubbleOfData rfl (.inr a)

theorem trineStationaryFace_upper (a : TrineFaceFibre F aL x side) :
    faceUpper (trineStationaryFace a) = side := by
  cases side <;> rfl

theorem trineStationaryFace_node_mem (a : TrineFaceFibre F aL x side)
    (d : PolygonDomain 1) (node : ℝ) :
    originalNodeFlag d side node ∈ d.side (faceSideIndex (trineStationaryFace a)) := by
  change originalNodeFlag d side node ∈
    d.side (DiscFaceBuildings.sideIndex (faceUpper (trineStationaryFace a)))
  rw [trineStationaryFace_upper]
  exact originalNodeFlag_mem_side d side node

/-- The original local marked disc and its mark are preserved exactly. -/
theorem trineStationaryFace_markedReadout (a : TrineFaceFibre F aL x side) (ζ : ℂ) :
    faceHalfPlaneMap (trineStationaryFace a) (faceRepOut (trineStationaryFace a)) ζ =
      (fibreRepresentative a).map.val
        (((fibreRepresentative a).mark 0 : ℂ) * ((ζ - Complex.I) / (ζ + Complex.I))) := by
  cases side <;> rfl

/-- The same local Maslov-two class fixes the actual normalized disc area. -/
theorem trineStationaryFace_area (a : TrineFaceFibre F aL x side)
    (v : FaceRep (trineStationaryFace a)) :
    v.val.map.val.area trineProductForm = 2 * Real.pi := by
  cases side
  · apply (trineNativeBoundaryDisc_area_eq_two_pi_iff false v.val.map.val).2
    rw [v.val.class_eq]
    exact a.1.property
  · apply (trineNativeBoundaryDisc_area_eq_two_pi_iff true v.val.map.val).2
    rw [v.val.class_eq]
    exact a.1.property

/-- The literal local strip class is the full class of the same labelled
disc face. No scalar character is substituted for the integral class. -/
theorem trineStationaryFace_class (a : TrineFaceFibre F aL x side)
    (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side a.1.val).val) :
    stripClassWithLabels (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true g =
      PolygonClass.disc (X := TopCat.of TrineProduct) (stripLabels globalTrine globalEquators)
        (faceFibre (trineStationaryFace a)).1 (faceFibre (trineStationaryFace a)).2.2.1.val := by
  rw [chordStationaryStrip_polygonClass_zero, zero_add] at hg
  rw [← NativeRetainedUnaryGeometry.Trine.class_transport F aL g, hg]
  cases side <;> rfl

end Trine

end JainFirst.Unconditional.DiscRawFullConvergence
