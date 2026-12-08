module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteRootWindow
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteInteriorRoot
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundarySelected
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCylindricalGradient

/-! The literal first signed disc at its original cylindrical site.
Actual maximality discharges all selected intermediate clean tests. -/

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
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "HP" => boundaryHalfPlane

theorem packed_original_signed_disc_mark (hB : ∀ n, (u n).energy ≤ B)
    (inner : Fin P.size) (top : Bool) (hEdge : (P.actual.shapes.shape inner).edge = some top)
    (hRoot : ¬∃ j, NativeAffineParent P.packing.center P.packing.scale P.packing.attachment inner j) :
    (P.payload.terminal inner).payload.attachmentValue = (A.roots (P.payload.root inner)).filledValue := by
  let j := P.payload.root inner
  obtain ⟨J⟩ := P.site_geometry j
  obtain ⟨V⟩ := P.site_root_window j
  have he := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heG := source_graph_embedding_isometry he
  have hEG := retained_cylindrical_bubble_graph_embedding (edge := edge)
  have hc := retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c
  have hq := P.packed_edge_root_coordinate hEdge
  have hFullTrace : V.full j.2.val ∈ if top then Uret else A.siteLower j.1 j.2.val := by
    rw [V.full_exact]
    exact A.site_filled_trace j top hq
  have hm := original_moving_boundary_root_mark_of_actual_maximality
    P.gap P.payload P.retains P.maximal P.actual inner J.compact J.confined J.graph hq
    (Eventually.of_forall fun n ↦ hB (P.packing.subsequence n)) (A.site_mem_closedStrip j)
    he.isEmbedding (e).isImmersion heG hEG.isImmersion J.smoothRead J.lowerLag J.upperLag
    J.lowerClosed J.upperClosed hc J.first (J.edgeLag top) (J.edgeClosed top)
    (J.edge_range top) (J.trace_closed_edge top hq) J.physicalRead J.trace_ball J.finish
    J.horizontal J.vertical hRoot hEdge V.window V.fill V.member (J.frozen_edge top hq _ hFullTrace)
  exact hm.trans V.full_exact

end CylindricalBubbleAllSitePacking

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_original_signed_disc_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_original_signed_disc_mark
