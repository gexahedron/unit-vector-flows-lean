module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteRootMarks
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteEdgeMarks

/-! Actual original compact bubble trees at every concentration site
of the paper's fixed and pulled-back comparisons. The same verified
maximum supplies all affine rescalings, exact maps, jets, and matched
attachment values. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}

theorem compact_original_all_site_extraction_for
    {Pminus Pplus : StripData Ω}
    {F : CompactContinuationFamily (E := E) Pminus Pplus} {b : HilbertParameters}
    (h : CompactSelectedBubbleWindowsFor F b L₀ L₁) :
    CompactOriginalAllSiteExtractionFor F b L₀ L₁ := by
  obtain ⟨hL,hU,δc,hδc,δe,hδe,χ,hχ,hSeq⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨W⟩ := exists_compact_forest_level_readback (hSeq u hB)
  obtain ⟨A⟩ := exists_compact_actual_forest_packing F b u W hL hU hB
  obtain ⟨T,_⟩ := exists_compact_original_all_site_extraction W A
    (compact_actual_forest_root_marks_equal F b u W A hL hU hB)
    (fun i j z hNear _ hAt ↦ compact_actual_forest_edge_marks_equal F b u W A hL hU hB i j z hNear hAt)
  exact ⟨W,⟨T⟩⟩

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  ContinuationCentralEquationPassage JainFirst.Unconditional.ContinuationRemovable

section Paper

variable {V : Type} [Fintype V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- All original compact bubble trees at the actual selected sites of this paper comparison. -/
theorem ordinary_stage_compact_original_all_site_extraction
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactOriginalAllSiteExtractionFor F b G.vertexConstraint (edgeStage s) :=
  compact_original_all_site_extraction_for (ordinary_stage_compact_bubble_windows G φ P₀ P₁ s F b)

/-- All original compact bubble trees at the actual selected sites of this paper comparison. -/
theorem ordinary_stage_compact_final_original_all_site_extraction
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactOriginalAllSiteExtractionFor F b (chordFinalLower (P₀.data s) G.vertexConstraint) (edgeStage s) :=
  compact_original_all_site_extraction_for (ordinary_stage_compact_final_bubble_windows G φ P₀ P₁ s F b)

variable (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}

local notation "Uend" i:max => nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
local notation "Moved" => originalMovedLower G hRef upper hUpper a

/-- All original compact bubble trees at the actual selected sites of this paper comparison. -/
theorem retained_compact_image_physical_original_all_site_extraction
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactOriginalAllSiteExtractionFor F b G.vertexConstraint (Uend i).support :=
  compact_original_all_site_extraction_for (retained_compact_image_physical_bubble_windows G φ edge hR hQ p₀ p₁ i F b)

/-- All original compact bubble trees at the actual selected sites of this paper comparison. -/
theorem retained_compact_image_final_original_all_site_extraction
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactOriginalAllSiteExtractionFor F b Moved (Uend i).support :=
  compact_original_all_site_extraction_for (retained_compact_image_final_bubble_windows G φ edge hR hQ p₀ p₁ i F b)

/-- All original compact bubble trees at the actual selected sites of this paper comparison. -/
theorem ordinary_retained_false_physical_original_all_site_extraction
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactOriginalAllSiteExtractionFor F b G.vertexConstraint (edgeStage s) :=
  compact_original_all_site_extraction_for (ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s p forward F b)

/-- All original compact bubble trees at the actual selected sites of this paper comparison. -/
theorem ordinary_retained_false_final_original_all_site_extraction
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (hMoved : chordFinalLower (P.data s) G.vertexConstraint = Moved)
    (F : CompactContinuationFamily
      (if forward then chordFinalFrameData (P.data s) hΩ
        else chordFinalFrameData (Q.data p (s,false)) hΩ)
      (if forward then chordFinalFrameData (Q.data p (s,false)) hΩ
        else chordFinalFrameData (P.data s) hΩ)) (b : HilbertParameters) :
    CompactOriginalAllSiteExtractionFor F b Moved (edgeStage s) :=
  compact_original_all_site_extraction_for (ordinary_retained_false_final_bubble_windows G φ edge hR P hQ s p forward hMoved F b)

end Paper


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_all_site_extraction_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_all_site_extraction_for

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_original_all_site_extraction
