module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientStateParentClock
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientReadyCutUpdate
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestPostorderInduction
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts

import all JainFirst.StripCompactnessRescaling

/-! Finite coefficient-class excision of the actual original bubble forest.
The original maximal all-site producer gives the common parent clock.
Every later supplied strict selection is preserved, and finite postorder
induction constructs each continuous cut internally. The full original
ends and coefficient-node sum remain in the resulting completed state.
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


open ContinuationLevelClass ContinuationMovingCoefficientLabels

local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Excise every node of the actual original forest on the fixed common
coefficient pair. An arbitrary extra strict selection may be inserted
after the one parent clock and before the actual finite construction.

The output is a completed cut state: it includes the full end paths,
small errors on every final root cap and exterior, the slow full-cut
schedules, and the exact sum of the original coefficient node classes.
No state-update, image-control or class-conservation premise is assumed. -/
theorem exists_complete_coefficient_forest_cut_state
    (hB : ∀ n,(u n).energy ≤ B)
    (T : OriginalRescaledMatchedBubbleTrees P.packing A.roots)
    (hRoot : T.forest.root = P.payload.root)
    (hNearest : NativeForestNearestRows T.forest) :
    ∃ (hLo : ∀ r,(A.roots r).lower ⊆ Low)
      (hHi : ∀ r,(A.roots r).upper ⊆ Uret)
      (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ Low)
      (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ Uret),
      ∃ commonClock : ℕ → ℕ,StrictMono commonClock ∧
        StrictMono (P.packing.subsequence ∘ commonClock) ∧
        ∀ extra : ℕ → ℕ,StrictMono extra →
          ∃ final : ℕ → ℕ,StrictMono final ∧
            Nonempty (CoefficientForestCutState P.actual T hLo hHi
              hOriginalLo hOriginalHi Finset.univ
              (commonClock ∘ extra ∘ final)) := by
  classical
  have hLo : ∀ r,(A.roots r).lower ⊆ Low := by
    intro r
    exact selectedTrack_subset_movingCoefficientLower
      G edge hRef upper hUpper a WB forward
      (cylindricalOrderedRootTime A.ordered.zeroIndex A.endSign r.1 r.2.val)
  have hHi : ∀ r,(A.roots r).upper ⊆ Uret := fun _ ↦ Subset.rfl
  have hOriginalLo : ∀ n x,(u n).map (x,0) ∈ Low := by
    intro n x
    exact selectedTrack_subset_movingCoefficientLower
      G edge hRef upper hUpper a WB forward x ((u n).atLower x)
  have hOriginalHi : ∀ n x,(u n).map (x,1) ∈ Uret :=
    fun n ↦ (u n).atUpper
  obtain ⟨ret⟩ := nonempty_movingCoefficientSquareNeighborhoodRetracts
    G φ edge hRef upper hUpper a hR s
    ⟨(u 0).map (0,0),hOriginalLo 0 0⟩
    ⟨(u 0).map (0,1),hOriginalHi 0 0⟩
  let jlo := coefficientLowerEmbedding G φ edge
    (originalHeightData hRef upper hUpper a (∅,false))
  let jhi := upperEmbedding edge hR s
  have hlo : Low = range jlo :=
    (coefficientLowerEmbedding_range_eq_movingCoefficientLower
      G φ edge hRef upper hUpper a).symm
  have hhi : Uret = range jhi := by
    rw [upperBrane_support]
    exact (upperEmbedding_range edge hR s).symm
  have hClosedLo : IsClosed Low :=
    isClosed_movingCoefficientLower G edge hRef upper hUpper a
  have hClosedHi : IsClosed Uret := by
    rw [hhi]
    exact (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  obtain ⟨commonClock,hCommon,hOriginal,hRestore⟩ :=
    P.exists_coefficient_state_parent_clock hB T hNearest
      hLo hHi hOriginalLo hOriginalHi
  refine ⟨hLo,hHi,hOriginalLo,hOriginalHi,commonClock,hCommon,hOriginal,?_⟩
  intro extra hExtra
  let State : Finset (Fin P.size) → Prop := fun done ↦
    ∃ η : ℕ → ℕ,StrictMono η ∧
      Nonempty (CoefficientForestCutState P.actual T hLo hHi
        hOriginalLo hOriginalHi done (commonClock ∘ extra ∘ η))
  have hInitial : State ∅ := by
    refine ⟨id,strictMono_id,?_⟩
    exact ⟨CoefficientForestCutState.initial
      (commonClock ∘ extra ∘ id) (hCommon.comp (hExtra.comp strictMono_id))⟩
  have hStep : ∀ (done : Finset (Fin P.size)) (node : Fin P.size),
      (∀ j ∈ done,∀ child,T.forest.IsParent j child → child ∈ done) →
      node ∉ done →
      (∀ child,T.forest.IsParent node child → child ∈ done) →
      State done → State (insert node done) := by
    intro done node _hClosed hNode hReady hState
    obtain ⟨η,hη,⟨S⟩⟩ := hState
    have hRead := hRestore (extra ∘ η) (hExtra.comp hη)
      done node hNode hReady S
    obtain ⟨τ,hτ,hNext⟩ := coefficient_state_ready_node_update
      P.actual ret hClosedLo hClosedHi
      jlo.isSmoothEmbedding hlo jhi.isSmoothEmbedding hhi
      T hRoot hLo hHi hNearest hOriginalLo hOriginalHi
      S node hNode hReady hRead
    refine ⟨η ∘ τ,hη.comp hτ,?_⟩
    exact hNext
  exact T.forest.processed_state_induction State hStep ∅
    (by intro j hj; exact (Finset.notMem_empty j hj).elim) hInitial

end CylindricalBubbleAllSitePacking

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_complete_coefficient_forest_cut_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_complete_coefficient_forest_cut_state
