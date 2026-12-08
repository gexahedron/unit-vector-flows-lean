module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestActualMarks

/-! Output on one actual retained cylindrical sequence, with the
four distinct analytic attachment cases applied to the literal
selected chart shapes. No further packing is chosen here. -/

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

structure CylindricalBubbleAllSiteExtraction
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ) where
  chosen : CylindricalBubbleAllSitePacking hQ W s p b A
  trees : OriginalRescaledMatchedBubbleTrees chosen.packing A.roots
  root_exact : trees.forest.root = chosen.payload.root
  payload_exact : HEq trees.forest.bubble (fun i ↦ (chosen.payload.terminal i).payload)
  original_indices : chosen.packing.subsequence = A.ordered.subsequence ∘ (chosen.τ ∘ chosen.retains.select)

/-- Apply the original affine forest assembler directly to the given
exact moving/cylindrical mark results. The actual centered levels,
seed tags, and raw physical chart derivatives are retained. -/
theorem exists_cylindrical_bubble_all_site_extraction_of_marks
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (P : CylindricalBubbleAllSitePacking hQ W s p b A)
    (hRoot : ∀ i, (¬∃ j, NativeAffineParent P.packing.center P.packing.scale P.packing.attachment i j) →
      (P.payload.terminal i).payload.attachmentValue = (A.roots (P.payload.root i)).filledValue)
    (hPlane : ∀ i j z, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = none → (P.actual.shapes.shape j).edge = none →
      (P.payload.terminal i).payload.attachmentValue = P.packing.map j z)
    (hBoundary : ∀ i j z top, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = some top → (P.actual.shapes.shape j).edge = some top →
      z.im = 0 → (P.payload.terminal i).payload.attachmentValue = P.packing.map j z)
    (hInteriorInDisc : ∀ i j z top, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = none → (P.actual.shapes.shape j).edge = some top →
      0 < z.im → (P.payload.terminal i).payload.attachmentValue = P.packing.map j z)
    (hClearance : ∀ i j z top, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = none → (P.actual.shapes.shape j).edge = some top →
      z.im = 0 → (P.payload.terminal i).payload.attachmentValue = P.packing.map j z) :
    ∃ B : CylindricalBubbleAllSiteExtraction hQ W s p b A, B.chosen = P := by
  obtain ⟨hSeed,hOrder,hUnique⟩ := P.site_premises
  obtain ⟨T,hT,hM,_⟩ := exists_original_rescalings_of_actual_neck_marks P.payload P.retains P.actual
    hSeed hOrder hUnique (fun j ↦ A.filledLevel j.1 j.2.val)
    hRoot hPlane hBoundary hInteriorInDisc hClearance
  exact ⟨⟨P,T,hT,hM,P.sequence_exact⟩,rfl⟩

/-- Literal retained cylindrical output of the paper's extraction.
No forest, mark match or chosen common clock is passed in. -/
def CylindricalBubbleAllSiteExtractionFor (K : CylFamily) (c : HilbertParameters) : Prop :=
  ∃ (δc δe χ : ℝ), 0 < δc ∧ 0 < δe ∧ 0 < χ ∧
    ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
      {o : HamiltonianChord Aret (Lret chordStart) Uret}
      (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
      ∃ A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ,
        Nonempty (CylindricalBubbleAllSiteExtraction hQ W s p b A)

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_extraction_of_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_extraction_of_marks
