module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSitePaper

/-! Canonical compact paper cases: transporting the indexed family
along the actual parameter-zero seed equality leaves its prescribed
member, its complete endpoint paths and its continuation maps intact. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 NativeInterface.V2 Analysis JainFirst.Pairwise
  Pairwise.NativeCylindricalOriginalEnds Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}

local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "Uend" i:max => nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
local notation "Pseed" => originalHeightData hRef upper hUpper a
local notation "Pfinal" => originalFinalData hRef upper hUpper a
local notation "Moved" => originalMovedLower G hRef upper hUpper a

/-- All-site extraction for the literal unperturbed compact image
comparison. The quantified family is the caller's original K. -/
theorem canonical_compact_physical_original_all_site_extraction
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (i : Finset E × Bool) (b : HilbertParameters) :
    ∀ K : CompactContinuationFamily (Pseed i) (Pseed i),
      CompactOriginalAllSiteExtractionFor K b G.vertexConstraint (Uend i).support := by
  rw [← (hQ 0 i).2.2.2.2.1]
  intro K
  exact retained_compact_image_physical_original_all_site_extraction G φ edge hR hQ 0 0 i K b

/-- All-site extraction in the canonical final frame with its actual
time-one lower image, not a physical-frame substitute. -/
theorem canonical_compact_final_original_all_site_extraction
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (i : Finset E × Bool) (b : HilbertParameters) :
    ∀ K : CompactContinuationFamily (Pfinal i) (Pfinal i),
      CompactOriginalAllSiteExtractionFor K b (chordFinalLower (Pseed i) G.vertexConstraint)
        (Uend i).support := by
  rw [← originalMovedLower_eq_finalLower G hRef upper hUpper a i]
  change ∀ K : CompactContinuationFamily
      (chordFinalFrameData (Pseed i) hΩ) (chordFinalFrameData (Pseed i) hΩ),
    CompactOriginalAllSiteExtractionFor K b Moved (Uend i).support
  rw [← (hQ 0 i).2.2.2.2.1]
  intro K
  exact retained_compact_image_final_original_all_site_extraction G φ edge hR hQ 0 0 i K b

/-- For either orientation of the ordinary/selected-incoming compact
comparison the two presentations of the upper label are literally
equal. Preserve the paper's native trace-end support in the conclusion. -/
theorem ordinary_selected_incoming_original_all_site_extraction
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool) (b : HilbertParameters) :
    ∀ K : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s),
      CompactOriginalAllSiteExtractionFor K b G.vertexConstraint (Uend (s,false)).support := by
  rw [compact_false_image_upper_support edge hR s]
  intro K
  exact ordinary_retained_false_physical_original_all_site_extraction
    G φ edge hR P hQ s p forward K b

/-- For either orientation of the ordinary/canonical-incoming compact
comparison, the parameter-zero seed identity applies to the actual
indexed problem and not merely to its Hamiltonian. -/
theorem ordinary_canonical_incoming_original_all_site_extraction
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (forward : Bool) (b : HilbertParameters) :
    ∀ K : CompactContinuationFamily
      (if forward then P.data s else Pseed (s,false))
      (if forward then Pseed (s,false) else P.data s),
      CompactOriginalAllSiteExtractionFor K b G.vertexConstraint (Uend (s,false)).support := by
  rw [← (hQ 0 (s,false)).2.2.2.2.1]
  exact ordinary_selected_incoming_original_all_site_extraction G φ edge hR P hQ s 0 forward b

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.canonical_compact_physical_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.canonical_compact_physical_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.canonical_compact_final_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.canonical_compact_final_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_selected_incoming_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_selected_incoming_original_all_site_extraction

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_canonical_incoming_original_all_site_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_canonical_incoming_original_all_site_extraction
