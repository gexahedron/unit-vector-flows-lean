module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteSelectedPacket
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteOriginalMixed
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePackedMarks
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteMixedMarks

/-! The retained cylindrical paper family: the exact original finite
selected packing, all internal and root marks, and literal rescaled maps
and jets at every actual concentration site. -/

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

/-- The selected original moving comparison extracts all genuinely
concentrating trees on one original clock. This is the native
continuation datum, with its actual lower trace and either signed
escaping profile, not a separately postulated no-neck family. -/
theorem retained_cylindrical_original_all_site_extraction
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s) :
    CylindricalBubbleAllSiteExtractionFor hQ W s p b K c := by
  obtain ⟨δc,δe,χ,hδc,hδe,hχ,hSeq⟩ :=
    retained_cylindrical_all_site_maximum_packet hQ W s p b K c he
  refine ⟨δc,δe,χ,hδc,hδe,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨A,⟨P⟩⟩ := hSeq u hB
  obtain ⟨T,_⟩ := exists_cylindrical_bubble_all_site_extraction_of_marks hQ W s p b A P
    (P.original_root_mark hB)
    (P.packed_plane_mark hB) (P.packed_same_edge_disc_mark hB) (P.packed_interior_disc_mark hB)
    (P.packed_outer_boundary_sphere_mark hB)
  exact ⟨A,⟨T⟩⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_original_all_site_extraction
