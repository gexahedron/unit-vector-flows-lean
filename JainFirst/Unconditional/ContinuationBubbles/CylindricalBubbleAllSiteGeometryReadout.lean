module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteReadout
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometry
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapesEdges
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootGauge

/-! Read the original local gauge, signed physical root coordinates and
actual filled trace directly on the selected finite packing. -/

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

/-- Read the native graph on this precise level clock. In particular,
an escaping slice does not get the central moving taper, and the central
slice is not replaced by a frozen autonomous collar. -/
theorem site_geometry (j : A.Site) :
    Nonempty (CylindricalBubbleAllSiteGeometry u P.packing.subsequence
      ((A.ordered.centre j.1 ∘ P.τ) ∘ P.retains.select)
      (A.siteDatum j.1) j.2.val Bret (A.siteLower j.1 j.2.val) Uret) := by
  by_cases hj : j.1 = A.ordered.zeroIndex
  · obtain ⟨_,hD,hLo,_⟩ := A.original_central_root_fields j hj
    rw [P.original_central_root_shift j hj,hD,hLo]
    exact retained_cylindrical_central_all_site_geometry hQ W s p b K c u P.packing.subsequence j.2.val
  · obtain ⟨_,hD,hLo,_⟩ := A.original_signed_root_fields j hj
    rw [hD,hLo]
    exact retained_cylindrical_signed_all_site_geometry hQ W s p b K c u
      (P.signed_profile_exact ⟨j.1,hj⟩) j.2.val

/-- Two actual nearest components retain exactly the same ordered
original site. Neither its level nor its puncture is selected again. -/
theorem nearest_root_eq {i j : Fin P.size} (h : immediateNativeAncestor P.packing i j) :
    P.payload.root j = P.payload.root i := by
  obtain ⟨_,hOrder,hUnique⟩ := P.site_premises
  exact (P.actual.shapes.classify_nearest_edge hOrder hUnique h).1.symm

theorem packed_edge_root_coordinate {i : Fin P.size} {top : Bool}
    (h : (P.actual.shapes.shape i).edge = some top) :
    (P.payload.root i).2.val.2 = if top then 1 else 0 :=
  (P.actual.shapes.shape i).literal_edge_root_coordinate (P.actual.shapes.anchors.anchor i) h

end CylindricalBubbleAllSitePacking

namespace CylindricalBubbleAllSiteLevelReadback

variable {hQ W s p b}
  (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)

theorem site_mem_closedStrip (j : A.Site) : j.2.val ∈ Floer.closedStrip := by
  by_cases hj : j.1 = A.ordered.zeroIndex
  · exact A.centralRemoval.punctures_in_strip (A.original_central_root_fields j hj).1
  · exact (A.endPackets ⟨j.1,hj⟩).2.1.punctures_in_strip (A.original_signed_root_fields j hj).1

theorem site_filled_confined (j : A.Site) : (A.roots j).filledValue ∈ Bret := by
  by_cases hj : j.1 = A.ordered.zeroIndex
  · rw [(A.original_central_root_fields j hj).2.2.2]
    exact A.centralRemoval.confined (A.site_mem_closedStrip j)
  · rw [(A.original_signed_root_fields j hj).2.2.2]
    exact (A.endPackets ⟨j.1,hj⟩).2.1.confined (A.site_mem_closedStrip j)

theorem site_filled_trace (j : A.Site) (top : Bool)
    (hq : j.2.val.2 = if top then 1 else 0) :
    (A.roots j).filledValue ∈ if top then Uret else A.siteLower j.1 j.2.val := by
  by_cases hj : j.1 = A.ordered.zeroIndex
  · obtain ⟨_,_,hLo,hFill⟩ := A.original_central_root_fields j hj
    rw [hLo,hFill]
    exact cylindrical_original_root_filled_trace A.centralRemoval top hq
  · obtain ⟨_,_,hLo,hFill⟩ := A.original_signed_root_fields j hj
    rw [hLo,hFill]
    exact cylindrical_original_root_filled_trace (A.endPackets ⟨j.1,hj⟩).2.1 top hq

end CylindricalBubbleAllSiteLevelReadback

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.site_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.site_geometry

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.nearest_root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.nearest_root_eq

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_edge_root_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.packed_edge_root_coordinate

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.site_filled_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.site_filled_trace
