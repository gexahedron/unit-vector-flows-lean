module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionOrdered

/-! Actual compact native positive bubbles for all six fixed-pair paper comparisons. -/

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

/-- Exact positive-area bubbles on the same selected original comparison sequence. -/
theorem ordinary_stage_compact_native_bubbles
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactNativeBubblesFor F b G.vertexConstraint (edgeStage s) :=
  compact_native_bubbles_for (ordinary_stage_compact_bubble_windows G φ P₀ P₁ s F b)

/-- Exact positive-area bubbles on the same selected original comparison sequence. -/
theorem ordinary_stage_compact_final_native_bubbles
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactNativeBubblesFor F b (chordFinalLower (P₀.data s) G.vertexConstraint) (edgeStage s) :=
  compact_native_bubbles_for (ordinary_stage_compact_final_bubble_windows G φ P₀ P₁ s F b)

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

/-- Exact positive-area bubbles on the same selected original comparison sequence. -/
theorem retained_compact_image_physical_native_bubbles
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactNativeBubblesFor F b G.vertexConstraint (Uend i).support :=
  compact_native_bubbles_for (retained_compact_image_physical_bubble_windows G φ edge hR hQ p₀ p₁ i F b)

/-- Exact positive-area bubbles on the same selected original comparison sequence. -/
theorem retained_compact_image_final_native_bubbles
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactNativeBubblesFor F b Moved (Uend i).support :=
  compact_native_bubbles_for (retained_compact_image_final_bubble_windows G φ edge hR hQ p₀ p₁ i F b)

/-- Exact positive-area bubbles on the same selected original comparison sequence. -/
theorem ordinary_retained_false_physical_native_bubbles
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactNativeBubblesFor F b G.vertexConstraint (edgeStage s) :=
  compact_native_bubbles_for (ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s p forward F b)

/-- Exact positive-area bubbles on the same selected original comparison sequence. -/
theorem ordinary_retained_false_final_native_bubbles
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
    CompactNativeBubblesFor F b Moved (edgeStage s) :=
  compact_native_bubbles_for (ordinary_retained_false_final_bubble_windows G φ edge hR P hQ s p forward hMoved F b)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_native_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_native_bubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_native_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_stage_compact_final_native_bubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_native_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_physical_native_bubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_native_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_compact_image_final_native_bubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_native_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_physical_native_bubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_native_bubbles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordinary_retained_false_final_native_bubbles
