module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsFilled
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPacking
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapNative
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction
public import JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevels

/-! Literal ordered levels for all-site cylindrical bubble extraction.
The moving central track, the autonomous signed tracks, every native
filled map, and every original concentration window remain on the
same clock. An output site uses its own frozen lower label, not a
replacement for the moving central boundary along the whole strip. -/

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

/-- The selected original lower clock of an ordered cylindrical site. -/
def cylindricalOrderedRootTime {N : ℕ} (zero : Fin (N+1))
    (endSign : {k : Fin (N+1) // k ≠ zero} → Bool) (k : Fin (N+1)) (q : R2) :
    ChordInterval :=
  cylindricalFrozenPayloadTime q (dite (k = zero)
    (fun (_ : k = zero) ↦ none)
    (fun (h : k ≠ zero) ↦ some (endSign ⟨k,h⟩)))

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

structure CylindricalBubbleAllSiteLevelReadback (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (δc δe B χ : ℝ) where
  length : ℕ
  raw : ContinuationCentreFamily (NativeChargedEscapingProfile Ends SignedLower Upper Carrier u δe B χ) length
  ordered : OrderedCentreRefinement raw
  centralPunctures : Finset ℂ
  centralLimit : R2 → Target
  centralFilled : R2 → Target
  count : (length : ℝ)*χ ≤ B
  central : OrderedCentralLevelOn u ordered.subsequence δc B centralPunctures centralLimit
  centralRemoval : NativePunctureRemovalOutcome (K.family.data c) (Lret ∘ stripParameter)
    (fun _ ↦ Uret) Bret (physicalPunctures centralPunctures) centralLimit centralFilled
  centralWindows : NativeSelectedBubbleWindows u ordered.subsequence (fun _ ↦ 0)
    δc Bret (physicalPunctures centralPunctures) centralLimit
  endSign : {j : Fin (length+1) // j ≠ ordered.zeroIndex} → Bool
  endPunctures : {j : Fin (length+1) // j ≠ ordered.zeroIndex} → Finset R2
  endLimit : {j : Fin (length+1) // j ≠ ordered.zeroIndex} → ℂ → Target
  endTest : {j : Fin (length+1) // j ≠ ordered.zeroIndex} → Set R2
  endRadius : {j : Fin (length+1) // j ≠ ordered.zeroIndex} → ℝ
  endFilled : {j : Fin (length+1) // j ≠ ordered.zeroIndex} → R2 → Target
  endPackets : ∀ j,
    NativeEscapingProfile Aret (SignedLower (endSign j)) Uret Bret u ordered.subsequence
      (ordered.centre j) (endSign j) δe B χ (endPunctures j) (endLimit j) (endTest j) (endRadius j) ∧
    NativePunctureRemovalOutcome (ContinuationData.ofStripData Aret)
      (fun _ ↦ SignedLower (endSign j)) (fun _ ↦ Uret) Bret
      (endPunctures j) (realRead (endLimit j)) (endFilled j) ∧
    NativeSelectedBubbleWindows u ordered.subsequence (ordered.centre j) δe Bret
      (endPunctures j) (realRead (endLimit j))
  originalBudget : (∫ q in Floer.closedStrip, localContinuationDensity (K.family.data c) centralFilled q) +
    (∑ j, ∫ q in Floer.closedStrip, localContinuationDensity (ContinuationData.ofStripData Aret) (endFilled j) q) ≤ B
  residual : ∀ V : Set R2, IsCompact V → V ⊆ Floer.closedStrip →
    ∀ a : ℕ → ℝ, (∀ j, Tendsto (fun n ↦ |a n - ordered.centre j n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u V (ordered.subsequence n) (a n)) atTop (𝓝 0)

/-- Read the filled and concentrating maps from the same existing
retained ordered-level selection. The translated energy budget and
residual away from every chosen level are retained literally. -/
theorem exists_cylindrical_bubble_all_site_levels
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hδc : 0 < δc) (hδe : 0 < δe)
    (hOrdered : OrderedNativeSelectedContinuationLevels Ends SignedLower Upper Carrier u δc δe B χ) :
    Nonempty (CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ) := by
  obtain ⟨N,F,S,Zc,vc,hCost,hCentral,hFilled,hResidual⟩ :=
    retained_cylindrical_ordered_removed_levels hQ W s p b K c u hOrdered
  obtain ⟨wc,hC,hWin,sgn,Z,v,Qw,Rw,w,hE,hBudget⟩ :=
    retained_cylindrical_filled_selected_bubble_windows hQ W s p b K c u S hδc hδe hCentral hFilled
  have hZero : S.centre S.zeroIndex = fun _ ↦ 0 := funext S.literal_zero
  have hWin' : NativeSelectedBubbleWindows u S.subsequence (fun _ ↦ 0)
      δc Bret (physicalPunctures Zc) vc := hZero ▸ hWin
  exact ⟨⟨N,F,S,Zc,vc,wc,hCost,hCentral,hC,hWin',sgn,Z,v,Qw,Rw,w,hE,hBudget,hResidual⟩⟩

namespace CylindricalBubbleAllSiteLevelReadback

variable {hQ W s p b}
  {K : Family G φ edge hRef upper hUpper hR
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
  (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)

def punctures : Fin (A.length+1) → Finset R2 :=
  orderedRootPunctures A.ordered.zeroIndex (physicalPunctures A.centralPunctures) A.endPunctures

abbrev Site : Type :=
  OrderedPhysicalRootSite (N := A.length)
    (orderedRootPunctures A.ordered.zeroIndex (physicalPunctures A.centralPunctures) A.endPunctures)

def siteDatum (j : Fin (A.length+1)) : ContinuationData Ω :=
  if j = A.ordered.zeroIndex then K.family.data c else ContinuationData.ofStripData Aret

def siteLower : Fin (A.length+1) → R2 → Set Target :=
  fun j q ↦ NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
    (NativeCylindricalAdmissible.bufferedWindow W) a forward
    (cylindricalOrderedRootTime A.ordered.zeroIndex A.endSign j q)

def filledLevel (j : Fin (A.length+1)) : R2 → Target :=
  dite (j = A.ordered.zeroIndex) (fun (_ : j = A.ordered.zeroIndex) ↦ A.centralFilled)
    (fun (h : j ≠ A.ordered.zeroIndex) ↦ A.endFilled ⟨j,h⟩)

def roots : (j : A.Site) → NativeBubbleRootDatum Ω :=
  fun j ↦ NativeBubbleRootDatum.mk (A.siteDatum j.1) j.2.val (A.siteLower j.1 j.2.val)
    Uret (A.filledLevel j.1 j.2.val)

end CylindricalBubbleAllSiteLevelReadback

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_levels
