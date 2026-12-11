module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientCutStateGeometry

import all JainFirst.StripCompactnessRescaling

/-! One actual original clock restores every ready coefficient-cut state.
The state's full cuts and proved geometry are fed directly to the actual
parent convergence theorem, including every unrepresented stored exception.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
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


open ContinuationLevelClass

/-- The original maximal all-site producer supplies one clock on which
every later completed-cut state has whole-domain convergence at each
ready node. The state is not asked for that convergence as a field. -/
theorem exists_coefficient_state_parent_clock
    (hB : ∀ n,(u n).energy ≤ B)
    (T : OriginalRescaledMatchedBubbleTrees P.packing A.roots)
    (hNearest : NativeForestNearestRows T.forest)
    {lo hi : Set Target}
    (hLo : ∀ r,(A.roots r).lower ⊆ lo) (hHi : ∀ r,(A.roots r).upper ⊆ hi)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (done : Finset (Fin P.size)) (node : Fin P.size),
        node ∉ done →
        (∀ child,T.forest.IsParent node child → child ∈ done) →
      ∀ S : CoefficientForestCutState P.actual T hLo hHi
        hOriginalLo hOriginalHi done (sel ∘ τ),
        TendstoLocallyUniformlyOn
          (fun n z ↦ signedStripPhysicalMap (S.square n)
            (L (planeRescale (P.packing.center node (sel (τ n)))
              (P.packing.scale node (sel (τ n))) z)))
          (P.packing.map node) atTop (P.packing.domain node) := by
  obtain ⟨sel,hSel,hOriginal,hRestore⟩ :=
    P.exists_ready_parent_whole_domain_clock hB T hNearest
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ done node hNode hReady S
  have hChildFront (child : Fin P.size) (hp : T.forest.IsParent node child) :
      child ∈ done ∧ ∀ parent,T.forest.IsParent parent child → parent ∉ done :=
    T.forest.ready_child_mem_processed_frontier done node hNode hReady hp
  have hChildWidth : ∀ child,T.forest.IsParent node child →
      Tendsto (fun n ↦ S.radius child n*|P.packing.scale child (sel (τ n))|/
        |P.packing.scale node (sel (τ n))|) atTop (𝓝 0) := by
    intro child hp
    obtain ⟨q,hq⟩ := hp
    exact S.parent_small child (hChildFront child ⟨q,hq⟩) node q hq
  exact hRestore τ hτ done node hNode S.processed_closed hReady S.radius
    (fun child hp ↦ S.radius_grows child (hChildFront child hp))
    hChildWidth
    (fun j hj hNe hForward hBack ↦
      S.incomparable_small j hj node hNe hForward hBack)
    (originalForestPhysicalCut P.actual (sel ∘ τ) S.radius) S.support
    (Eventually.of_forall fun n j _ z hStrip hOutside ↦
      S.exterior_readback n j z hStrip hOutside)
    S.error S.error_zero S.square S.caps S.exterior

end CylindricalBubbleAllSitePacking

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_coefficient_state_parent_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_coefficient_state_parent_clock
