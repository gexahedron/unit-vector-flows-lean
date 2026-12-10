module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePaper
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCompleteFilledLevelConvergence

/-! Actual extraction with nearest rows retained from its first forest
construction. The original chosen packing is unchanged. Full payload
correspondence is retained separately from the equality of root tags.
No nearest-parent property is asserted for an arbitrary weak extraction.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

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

open ContinuationLevelClass ContinuationMovingCoefficientLabels

namespace CylindricalBubbleAllSitePacking

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}

/-- Apply the actual root and four internal mark producers to the same
given original packing. The forest is constructed once with its nearest
rows retained, together with the full dependent frozen payload family. -/
theorem exists_actual_extraction_with_nearest_rows
    (P : CylindricalBubbleAllSitePacking hQ W s p b A)
    (hB : ∀ n,(u n).energy ≤ B) :
    ∃ X : CylindricalBubbleAllSiteExtraction hQ W s p b A,
      X.chosen = P ∧ NativeForestNearestRows X.trees.forest ∧
        HEq X.trees.forest.bubble (fun k ↦ (P.payload.terminal k).payload) := by
  obtain ⟨X,hChosen,hNearest⟩ :=
    exists_cylindrical_bubble_all_site_extraction_with_nearest_rows hQ W s p b A P
      (P.original_root_mark hB)
      (P.packed_plane_mark hB) (P.packed_same_edge_disc_mark hB)
      (P.packed_interior_disc_mark hB) (P.packed_outer_boundary_sphere_mark hB)
  refine ⟨X,hChosen,hNearest,?_⟩
  cases hChosen
  exact X.payload_exact

/-- The actual given packing admits one nearest extraction and a complete
coefficient-cut state with whole filled-level convergence. All cutting
and junction inputs are obtained internally. The explicit payload
identity refers to the original terminal family of the given packing. -/
theorem exists_actual_complete_state_with_whole_filled_levels
    (P : CylindricalBubbleAllSitePacking hQ W s p b A)
    (hB : ∀ n,(u n).energy ≤ B) :
    ∃ X : CylindricalBubbleAllSiteExtraction hQ W s p b A,
      X.chosen = P ∧ NativeForestNearestRows X.trees.forest ∧
        HEq X.trees.forest.bubble (fun k ↦ (P.payload.terminal k).payload) ∧
        ∃ (hLo : ∀ r,(A.roots r).lower ⊆
              movingCoefficientLower G edge hRef upper hUpper a)
          (hHi : ∀ r,(A.roots r).upper ⊆ Uret)
          (hOriginalLo : ∀ n x,(u n).map (x,0) ∈
              movingCoefficientLower G edge hRef upper hUpper a)
          (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ Uret),
          ∃ σ : ℕ → ℕ,StrictMono σ ∧
            StrictMono (X.chosen.packing.subsequence ∘ σ) ∧
            ∃ S : CoefficientForestCutState X.chosen.actual X.trees hLo hHi
              hOriginalLo hOriginalHi Finset.univ σ,
              ∀ j : Fin (A.length+1),
                TendstoLocallyUniformlyOn
                  (fun n x ↦ signedStripPhysicalMap (S.square n)
                    (x+(A.ordered.centre j
                      (X.chosen.τ (X.chosen.retains.select (σ n))),0)))
                  (A.filledLevel j) atTop Floer.closedStrip := by
  obtain ⟨X,hChosen,hNearest,hPayload⟩ :=
    P.exists_actual_extraction_with_nearest_rows hB
  refine ⟨X,hChosen,hNearest,hPayload,?_⟩
  exact X.exists_complete_coefficient_state_with_whole_filled_levels hB hNearest

end CylindricalBubbleAllSitePacking

/-- The original retained cylindrical family produces an extraction
whose actual nearest rows and complete frozen payload family are
retained. This uses the same maximum-packet and mark inputs as the
existing paper extraction theorem, with no additional analytic premise. -/
theorem retained_cylindrical_original_all_site_extraction_with_nearest_rows
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s) :
    ∃ (δc δe χ : ℝ),0 < δc ∧ 0 < δe ∧ 0 < χ ∧
      ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
        {o : HamiltonianChord Aret (Lret chordStart) Uret}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
        {B : ℝ},(∀ n,(u n).energy ≤ B) →
        ∃ A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ,
          ∃ X : CylindricalBubbleAllSiteExtraction hQ W s p b A,
            NativeForestNearestRows X.trees.forest ∧
              HEq X.trees.forest.bubble
                (fun k ↦ (X.chosen.payload.terminal k).payload) := by
  obtain ⟨δc,δe,χ,hδc,hδe,hχ,hSeq⟩ :=
    retained_cylindrical_all_site_maximum_packet hQ W s p b K c he
  refine ⟨δc,δe,χ,hδc,hδe,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨A,⟨P⟩⟩ := hSeq u hB
  obtain ⟨X,_hChosen,hNearest,_hPayload⟩ :=
    P.exists_actual_extraction_with_nearest_rows hB
  exact ⟨A,X,hNearest,X.payload_exact⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_actual_extraction_with_nearest_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_actual_extraction_with_nearest_rows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_actual_complete_state_with_whole_filled_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_actual_complete_state_with_whole_filled_levels

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_original_all_site_extraction_with_nearest_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_original_all_site_extraction_with_nearest_rows
