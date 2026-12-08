module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryReadout
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestFourNecks
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlane
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedInteriorDisc
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCylindricalGradient

/-! Exact packed cylindrical sphere/sphere and positive-height sphere/disc
marks on the selected actual-map maximum. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Ends" => (fun _ : Bool ↦ Aret)
local notation "SignedLower" => (fun plus : Bool ↦ Lret (if plus then chordFinish else chordStart))
local notation "Upper" => (fun _ : Bool ↦ Uret)
local notation "Carrier" => (fun _ : Bool ↦ Bret)

variable {K : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}

namespace CylindricalBubbleAllSitePacking

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}
  (P : CylindricalBubbleAllSitePacking hQ W s p b A)

local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)

theorem packed_plane_mark (hB : ∀ n, (u n).energy ≤ B)
    (inner outer : Fin P.size) (z : ℂ) (hNear : PhysicalNearestNeck P.packing inner outer z)
    (hInner : (P.actual.shapes.shape inner).edge = none)
    (hOuter : (P.actual.shapes.shape outer).edge = none) :
    (P.payload.terminal inner).payload.attachmentValue = P.packing.map outer z := by
  obtain ⟨_,hOrder,hUnique⟩ := P.site_premises
  obtain ⟨J⟩ := P.site_geometry (P.payload.root inner)
  have he := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heG := source_graph_embedding_isometry he
  have hEG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  have hClamp := retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c
  obtain ⟨_,_,_,_,_,⟨C⟩⟩ :=
    cylindrical_actual_sphere_to_nearest_packed_plane_chain P.gap P.payload P.retains P.maximal P.actual
      hOrder hUnique inner outer hNear.nearest hInner hOuter hNear.coordinate
      J.compact J.confined J.graph (Eventually.of_forall fun n ↦ hB (P.packing.subsequence n))
      he.isEmbedding (e).isImmersion heG hEG J.smoothRead J.lowerLag J.upperLag J.lowerClosed J.upperClosed
      hClamp J.graph_first J.physicalRead J.trace_ball J.finish
  exact C.mark_eq

theorem packed_interior_disc_mark (hB : ∀ n, (u n).energy ≤ B)
    (inner outer : Fin P.size) (z : ℂ) (top : Bool)
    (hNear : PhysicalNearestNeck P.packing inner outer z)
    (hInner : (P.actual.shapes.shape inner).edge = none)
    (hOuter : (P.actual.shapes.shape outer).edge = some top) (hz : 0 < z.im) :
    (P.payload.terminal inner).payload.attachmentValue = P.packing.map outer z := by
  obtain ⟨_,hOrder,hUnique⟩ := P.site_premises
  obtain ⟨J⟩ := P.site_geometry (P.payload.root inner)
  have he := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heG := source_graph_embedding_isometry he
  have hEG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  have hClamp := retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c
  obtain ⟨_,_,_,_,_,⟨C⟩⟩ :=
    cylindrical_actual_sphere_to_nearest_packed_interior_disc_chain P.gap P.payload P.retains P.maximal P.actual
      hOrder hUnique inner outer hNear.nearest hInner hOuter hz hNear.coordinate
      J.compact J.confined J.graph (Eventually.of_forall fun n ↦ hB (P.packing.subsequence n))
      he.isEmbedding (e).isImmersion heG hEG J.smoothRead J.lowerLag J.upperLag J.lowerClosed J.upperClosed
      hClamp J.graph_first J.physicalRead J.trace_ball J.finish
  exact C.mark_eq

end CylindricalBubbleAllSitePacking

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_plane_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_plane_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_interior_disc_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_interior_disc_mark
