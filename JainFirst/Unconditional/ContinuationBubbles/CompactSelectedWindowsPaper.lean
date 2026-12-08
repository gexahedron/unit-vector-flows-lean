module

public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindows

/-! Actual compact paper comparison windows on the original sphere
product: the selected ordinary and retained compact image families,
including exact final-time and supported mixed fixed-brane comparisons. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  ContinuationCentralEquationPassage JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Genuine windows at the original fixed ordinary-stage comparison. -/
theorem ordinary_stage_compact_bubble_windows
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactSelectedBubbleWindowsFor F b G.vertexConstraint (edgeStage s) :=
  compact_selected_bubble_windows_for (compact_removal_branes_vertex G φ)
    (compact_removal_branes_ordinary_upper s)
    (ordinary_stage_compact_removed_levels G φ P₀ P₁ s F b)

/-- Genuine windows in the actual common ordinary final-time frame. -/
theorem ordinary_stage_compact_final_bubble_windows
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactSelectedBubbleWindowsFor F b (chordFinalLower (P₀.data s) G.vertexConstraint) (edgeStage s) :=
  compact_selected_bubble_windows_for (compact_removal_branes_final_vertex G φ (P₀.data s))
    (compact_removal_branes_ordinary_upper s)
    (ordinary_stage_compact_final_removed_levels G φ P₀ P₁ s F b)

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

/-- Genuine physical windows on the literal retained compact image pair. -/
theorem retained_compact_image_physical_bubble_windows
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactSelectedBubbleWindowsFor F b G.vertexConstraint (Uend i).support :=
  compact_selected_bubble_windows_for (compact_removal_branes_vertex G φ)
    (compact_removal_branes_image_upper edge hR i)
    (retained_compact_image_physical_removed_levels G φ edge hR hQ p₀ p₁ i F b)

/-- Genuine windows on the selected actual moved-lower compact image pair. -/
theorem retained_compact_image_final_bubble_windows
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactSelectedBubbleWindowsFor F b Moved (Uend i).support := by
  have hL := compact_removal_branes_final_vertex G φ (Q.data p₀ i)
  rw [retained_compact_final_lower_eq_moved G φ edge hR hQ p₀ i] at hL
  exact compact_selected_bubble_windows_for hL (compact_removal_branes_image_upper edge hR i)
    (retained_compact_image_final_removed_levels G φ edge hR hQ p₀ p₁ i F b)

/-- Both directions of the actual physical comparison on its unchanged false-index pair. -/
theorem ordinary_retained_false_physical_bubble_windows
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactSelectedBubbleWindowsFor F b G.vertexConstraint (edgeStage s) :=
  compact_selected_bubble_windows_for (compact_removal_branes_vertex G φ)
    (compact_removal_branes_ordinary_upper s)
    (ordinary_retained_false_physical_removed_levels G φ edge hR P hQ s p forward F b)

/-- Both supported final-time directions on the literally common moved lower support. -/
theorem ordinary_retained_false_final_bubble_windows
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
    CompactSelectedBubbleWindowsFor F b Moved (edgeStage s) := by
  have hL := compact_removal_branes_final_vertex G φ (P.data s)
  rw [hMoved] at hL
  exact compact_selected_bubble_windows_for hL (compact_removal_branes_ordinary_upper s)
    (ordinary_retained_false_final_removed_levels G φ edge hR P hQ s p forward hMoved F b)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_bubble_windows
