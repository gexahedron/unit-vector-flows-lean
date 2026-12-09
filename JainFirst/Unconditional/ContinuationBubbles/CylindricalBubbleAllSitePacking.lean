module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevels
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalCylindrical
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalLevelOrder

/-! Exact chosen maximum over every concentration site of the
same retained moving/cylindrical continuation. Global original energy
gives literal local caps without choosing a new source region, sign,
translated level, or target. -/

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

namespace CylindricalBubbleAllSiteLevelReadback

variable {hQ W s p b}

/-- The selected original total energy is a cap on each original
compact rescaling; localization is not needed to choose this cap. -/
def rootCap (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (j : A.Site) : ℝ :=
  orderedRootAreaCaps A.ordered.zeroIndex (fun _ ↦ B) (fun _ _ ↦ B) j.1 j.2.val

end CylindricalBubbleAllSiteLevelReadback

structure CylindricalBubbleAllSitePacking
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ) where
  τ : ℕ → ℕ
  strict : StrictMono τ
  gap : FrozenPayloadRootGap (fun j : A.Site ↦ A.siteDatum j.1) (fun j ↦ j.2.val) (fun j ↦ A.siteLower j.1 j.2.val) (fun _ ↦ Uret) (fun _ ↦ Bret)
  seed : PhysicalAffinePacking u gap.η (Fintype.card A.Site)
  seedSites : Fin (Fintype.card A.Site) ≃ A.Site
  seedPayload : FrozenPayloadPackingOn (fun j : A.Site ↦ A.siteDatum j.1) (fun j ↦ j.2.val) (fun j ↦ A.siteLower j.1 j.2.val) (fun _ ↦ Uret) (fun _ ↦ Bret) seed
  seedRoot : seedPayload.root = seedSites
  seedSequence : seed.subsequence = A.ordered.subsequence ∘ τ
  seedAttachment : ∀ i, seed.attachment i = ∅
  seedChart : ∀ i : Fin (Fintype.card A.Site), NativePhysicalRootChart u
    (A.ordered.subsequence ∘ τ) (A.ordered.centre (seedSites i).1 ∘ τ) (seedSites i).2.val (A.rootCap (seedSites i))
  seedCentre : ∀ i, seed.center i = fun n ↦ compactRootPhysicalCenter (seedChart i).edge
    (A.ordered.centre (seedSites i).1 (τ n)) ((seedChart i).center n)
  seedScale : ∀ i, seed.scale i = fun n ↦ compactRootSignedScale (seedChart i).edge ((seedChart i).dilation n)
  seedMap : ∀ i, seed.map i = (seedChart i).map
  seedDomain : ∀ i, seed.domain i = (seedChart i).domain
  seedDomainShape : ∀ i, (seedChart i).domain = compactRootDomain (seedChart i).edge
  seedAreaCap : ∀ i, (∫ z in seed.domain i, boundaryAreaDensity Ω (seed.map i) (seed.domain i) z) ≤
    A.rootCap (seedSites i)
  size : ℕ
  packing : PhysicalAffinePacking u gap.η size
  payload : FrozenPayloadPackingTrimmed (fun j : A.Site ↦ A.siteDatum j.1) (fun j ↦ j.2.val) (fun j ↦ A.siteLower j.1 j.2.val) (fun _ ↦ Uret) (fun _ ↦ Bret) packing
  retains : FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull seedPayload) payload
  cardinal : Fintype.card A.Site ≤ size
  actual : FrozenPayloadPackingActualMaps (fun j : A.Site ↦ j.1)
    (fun i ↦ A.ordered.centre i ∘ τ) retains
  maximal : FrozenPayloadActualMapPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull seedPayload)
    gap (fun j : A.Site ↦ j.1) (fun i ↦ A.ordered.centre i ∘ τ) size

/-- Exact maximum on the same ordered filled packet. The central shift
remains identically zero; signed windows use their original shifts. -/
theorem exists_cylindrical_bubble_all_site_packing
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (hB : ∀ n, (u n).energy ≤ B) :
    Nonempty (CylindricalBubbleAllSitePacking hQ W s p b A) := by
  let hBudget : ∀ᶠ n in atTop, (u n).energy ≤ B := Eventually.of_forall hB
  have hCap (σ : ℕ → ℕ) (shift : ℕ → ℝ) (q : R2) :
      NativeBubbleWindowAreaCap u σ shift q B := by
    refine ⟨univ,MeasurableSet.univ,univ_mem,Eventually.of_forall fun n ↦ ?_⟩
    exact ((selected_shifted_bubble_density_control u σ shift n).2.2 univ).trans (hB (σ n))
  have hsigned (j : {j : Fin (A.length+1) // j ≠ A.ordered.zeroIndex}) :
      NativeEscapingProfile Aret (SignedLower (A.endSign j)) Uret Bret u A.ordered.subsequence
        (A.ordered.centre j) (A.endSign j) δe B χ (A.endPunctures j) (A.endLimit j)
          (A.endTest j) (A.endRadius j) ∧
        NativeSelectedBubbleWindows u A.ordered.subsequence (A.ordered.centre j) δe Bret
          (A.endPunctures j) (A.endLimit j ∘ LInv) :=
    ⟨(A.endPackets j).1,(A.endPackets j).2.2⟩
  obtain ⟨τ,hτ,η,P,e,Qp,hQp,hSub,hEmpty,hBody,N,P',Q',R',hCard,⟨actual⟩,hMax⟩ :=
    retained_cylindrical_maximal_actual_map_packing hQ W s p b K c u A.ordered A.centralWindows
      A.endSign A.endPunctures A.endLimit A.endTest A.endRadius hsigned (fun _ ↦ B) (fun _ _ ↦ B)
      (fun q _ ↦ hCap A.ordered.subsequence (fun _ ↦ 0) q)
      (fun j q _ ↦ hCap A.ordered.subsequence (A.ordered.centre j) q)
      ((u 0).energy_nonneg.trans (hB 0)) hBudget
  choose C hCen hScale hMap hDom hShape hArea using hBody
  exact ⟨⟨τ,hτ,η,P,e,Qp,hQp,hSub,hEmpty,C,hCen,hScale,hMap,hDom,hShape,hArea,
    N,P',Q',R',hCard,actual,hMax⟩⟩

namespace CylindricalBubbleAllSitePacking

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}
  (P : CylindricalBubbleAllSitePacking hQ W s p b A)

theorem sequence_exact :
    P.packing.subsequence = A.ordered.subsequence ∘ (P.τ ∘ P.retains.select) :=
  P.retains.selected_original_subsequence A.ordered P.τ P.seedSequence

theorem site_premises :
    Surjective (FrozenPayloadPackingTrimmed.ofFull P.seedPayload).root ∧
    (∀ i j, i < j → Tendsto (fun n ↦ (A.ordered.centre j ∘ P.τ) n -
      (A.ordered.centre i ∘ P.τ) n) atTop atTop) ∧
    Injective (fun j : A.Site ↦ (j.1,j.2.val)) :=
  selected_actual_map_forest_site_premises A.ordered P.τ P.strict P.seedPayload P.seedSites P.seedRoot

end CylindricalBubbleAllSitePacking

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_packing

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.site_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.site_premises
