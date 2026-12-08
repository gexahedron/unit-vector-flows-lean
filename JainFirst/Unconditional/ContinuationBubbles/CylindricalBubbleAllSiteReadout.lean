module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking

/-! Exact root and window projections on the chosen original maximum.
The central zero translation and each original signed collar are
read without reselecting a level, source, target or puncture. -/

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

theorem central_window_exact :
    NativeSelectedBubbleWindows u P.packing.subsequence (fun _ ↦ 0)
      δc Bret (physicalPunctures A.centralPunctures) A.centralLimit := by
  rw [P.sequence_exact]
  exact A.centralWindows.refine (P.strict.comp P.retains.select_strict)

theorem signed_window_exact (j : {j : Fin (A.length+1) // j ≠ A.ordered.zeroIndex}) :
    NativeSelectedBubbleWindows u P.packing.subsequence
      ((A.ordered.centre j ∘ P.τ) ∘ P.retains.select)
      δe Bret (A.endPunctures j) (realRead (A.endLimit j)) := by
  rw [P.sequence_exact]
  exact (A.endPackets j).2.2.refine (P.strict.comp P.retains.select_strict)

theorem signed_profile_exact (j : {j : Fin (A.length+1) // j ≠ A.ordered.zeroIndex}) :
    NativeEscapingProfile Aret (SignedLower (A.endSign j)) Uret Bret u P.packing.subsequence
      ((A.ordered.centre j ∘ P.τ) ∘ P.retains.select) (A.endSign j) δe B χ
      (A.endPunctures j) (A.endLimit j) (A.endTest j) (A.endRadius j) := by
  rw [P.sequence_exact]
  exact (A.endPackets j).1.refine (P.strict.comp P.retains.select_strict)

theorem original_central_root_shift (j : A.Site) (hj : j.1 = A.ordered.zeroIndex) :
    (A.ordered.centre j.1 ∘ P.τ) ∘ P.retains.select = fun _ ↦ 0 := by
  funext n
  rw [hj]
  exact A.ordered.literal_zero _

end CylindricalBubbleAllSitePacking

namespace CylindricalBubbleAllSiteLevelReadback

variable {hQ W s p b}
  (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)

theorem original_central_root_fields (j : A.Site) (hj : j.1 = A.ordered.zeroIndex) :
    j.2.val ∈ physicalPunctures A.centralPunctures ∧ A.siteDatum j.1 = K.family.data c ∧
      A.siteLower j.1 j.2.val = Lret (stripParameter j.2.val.1) ∧
      (A.roots j).filledValue = A.centralFilled j.2.val := by
  have hp := j.2.property
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [CylindricalBubbleAllSiteLevelReadback.punctures,orderedRootPunctures,hj,dite_true] using hp
  · simp only [CylindricalBubbleAllSiteLevelReadback.siteDatum,hj,ite_true]
  · simp only [CylindricalBubbleAllSiteLevelReadback.siteLower,cylindricalOrderedRootTime,
      hj,dite_true,cylindricalFrozenPayloadTime]
  · simp only [CylindricalBubbleAllSiteLevelReadback.roots,CylindricalBubbleAllSiteLevelReadback.filledLevel,
      hj,dite_true]

theorem original_signed_root_fields (j : A.Site) (hj : j.1 ≠ A.ordered.zeroIndex) :
    j.2.val ∈ A.endPunctures ⟨j.1,hj⟩ ∧ A.siteDatum j.1 = ContinuationData.ofStripData Aret ∧
      A.siteLower j.1 j.2.val = SignedLower (A.endSign ⟨j.1,hj⟩) ∧
      (A.roots j).filledValue = A.endFilled ⟨j.1,hj⟩ j.2.val := by
  have hp := j.2.property
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [CylindricalBubbleAllSiteLevelReadback.punctures,orderedRootPunctures,hj,dite_false] using hp
  · simp only [CylindricalBubbleAllSiteLevelReadback.siteDatum,hj,ite_false]
  · simp only [CylindricalBubbleAllSiteLevelReadback.siteLower,cylindricalOrderedRootTime,
      hj,dite_false,cylindricalFrozenPayloadTime]
  · simp only [CylindricalBubbleAllSiteLevelReadback.roots,CylindricalBubbleAllSiteLevelReadback.filledLevel,
      hj,dite_false]

end CylindricalBubbleAllSiteLevelReadback

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.central_window_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.central_window_exact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.signed_profile_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.signed_profile_exact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.original_central_root_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.original_central_root_fields

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.original_signed_root_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.original_signed_root_fields
