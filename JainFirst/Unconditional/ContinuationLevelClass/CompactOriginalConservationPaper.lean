module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSitePaper
public import JainFirst.Unconditional.ContinuationChordMatching.Paper

/-! Actual class conservation for the eight compact constructors of the
required continuation problems. Each result uses the existing original
selected-window family and the existing complete-chord/end interfaces of
that same problem. The general producer then constructs the original
maximum, nearest forest, junction clocks, filled levels and finite cuts.
The selected moving-cylinder constructor is handled separately. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  Pairwise.NativeCylindricalOriginalEnds Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  ContinuationCentralEquationPassage ContinuationChordEnds ContinuationChordMatching
  ContinuationRemovable ContinuationBubbles

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {ordinaryAxes : Dart E → Vec3} {ε : ℝ}
  {H : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

/-- The original ordinary compact comparison, with its complete original
forest and exact fixed-pair class identity. -/
theorem ordinary_compact_original_forest_class_conservation
    (Pm Pp : OrdinaryStageFamily G φ ordinaryAxes H aL) (s : Finset E)
    (K : CompactContinuationFamily (Pm.data s) (Pp.data s)) (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b G.vertexConstraint (edgeStage s) := by
  exact compact_original_forest_class_conservation_for K b
    (ordinary_levels Pm Pp s K b)
    (ordinary_autonomous Pm s) (ordinary_autonomous Pp s)
    (chordFiniteness G φ ordinaryAxes H aL Pm s)
    (chordFiniteness G φ ordinaryAxes H aL Pp s)
    (ordinary_stage_compact_bubble_windows G φ Pm Pp s K b)

variable {edge : E} {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

include hQ

/-- The selected compact image comparison at its literal retained end
members, preserving the original image upper label. -/
theorem selected_compact_original_forest_class_conservation
    (pminus pplus : HilbertParameters) (i : Finset E × Bool)
    (K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b G.vertexConstraint (Y i).support := by
  exact compact_original_forest_class_conservation_for K b
    (cylCompact_levels i (hQ pminus i).2.2.2.2.2.1
      (hQ pplus i).2.2.2.2.2.1 K b)
    (cylCompact_autonomous (Q.data pminus i) i (hQ pminus i).2.2.2.2.2.1)
    (cylCompact_autonomous (Q.data pplus i) i (hQ pplus i).2.2.2.2.2.1)
    (selected_chords_finite hQ pminus i) (selected_chords_finite hQ pplus i)
    (retained_compact_image_physical_bubble_windows G φ edge hR hQ pminus pplus i K b)

/-- The ordinary-to-selected-incoming compact comparison, with the
literal incoming image label and the caller's original family. -/
theorem ordinary_to_selected_incoming_original_forest_class_conservation
    (P : OrdinaryStageFamily G φ ordinaryAxes H aL) (s : Finset E)
    (p : HilbertParameters)
    (K : CompactContinuationFamily (P.data s) (Q.data p (s,false)))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b
      G.vertexConstraint (Y (s,false)).support := by
  have hWindows : CompactSelectedBubbleWindowsFor K b
      G.vertexConstraint (Y (s,false)).support := by
    rw [compact_false_image_upper_support edge hR s]
    exact ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s p true K b
  exact compact_original_forest_class_conservation_for K b
    (ordinaryToCyl_levels P s (hQ p (s,false)).2.2.2.2.2.1 K b)
    (ordinary_autonomous_incoming P s)
    (cylCompact_autonomous (Q.data p (s,false)) (s,false) (hQ p (s,false)).2.2.2.2.2.1)
    (ordinary_chords_finite_incoming P s) (selected_chords_finite hQ p (s,false))
    hWindows

/-- The reverse selected-incoming-to-ordinary comparison on its original
fixed labels and family. -/
theorem selected_incoming_to_ordinary_original_forest_class_conservation
    (P : OrdinaryStageFamily G φ ordinaryAxes H aL) (s : Finset E)
    (p : HilbertParameters)
    (K : CompactContinuationFamily (Q.data p (s,false)) (P.data s))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b
      G.vertexConstraint (Y (s,false)).support := by
  have hWindows : CompactSelectedBubbleWindowsFor K b
      G.vertexConstraint (Y (s,false)).support := by
    rw [compact_false_image_upper_support edge hR s]
    exact ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s p false K b
  exact compact_original_forest_class_conservation_for K b
    (cylToOrdinary_levels P s (hQ p (s,false)).2.2.2.2.2.1 K b)
    (cylCompact_autonomous (Q.data p (s,false)) (s,false) (hQ p (s,false)).2.2.2.2.2.1)
    (ordinary_autonomous_incoming P s)
    (selected_chords_finite hQ p (s,false)) (ordinary_chords_finite_incoming P s)
    hWindows

/-- The canonical physical compact comparison uses the exact parameter-zero
seed equality of the retained end family. Its indexed family is unchanged. -/
theorem compact_physical_original_forest_class_conservation
    (i : Finset E × Bool)
    (K : CompactContinuationFamily (Physical i) (Physical i))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b G.vertexConstraint (Y i).support := by
  have key : ∀ A : StripData (sphereProductForm (Dart E)), Q.data 0 i = A →
      ∀ Kf : CompactContinuationFamily A A,
        CompactSelectedBubbleWindowsFor Kf b G.vertexConstraint (Y i).support := by
    intro A hA Kf
    subst hA
    exact retained_compact_image_physical_bubble_windows G φ edge hR hQ 0 0 i Kf b
  exact compact_original_forest_class_conservation_for K b
    (cylCompact_levels i (physicalEnd_of_hQ hQ i) (physicalEnd_of_hQ hQ i) K b)
    (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
    (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
    (physical_chords_finite hQ i) (physical_chords_finite hQ i)
    (key (Physical i) (hQ 0 i).2.2.2.2.1 K)

/-- The canonical final-frame compact comparison retains its literal
time-one lower label and exact original final-frame family. -/
theorem compact_final_original_forest_class_conservation
    (i : Finset E × Bool)
    (K : CompactContinuationFamily (Final i) (Final i))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support := by
  have hMoved := retained_compact_final_lower_eq_moved G φ edge hR hQ 0 i
  have key : ∀ A : StripData (sphereProductForm (Dart E)), Q.data 0 i = A →
      ∀ Kf : CompactContinuationFamily
        (chordFinalFrameData A hσ) (chordFinalFrameData A hσ),
        CompactSelectedBubbleWindowsFor Kf b
          (chordFinalLower A G.vertexConstraint) (Y i).support := by
    intro A hA Kf
    subst hA
    rw [hMoved]
    exact retained_compact_image_final_bubble_windows G φ edge hR hQ 0 0 i Kf b
  exact compact_original_forest_class_conservation_for K b
    (compactFinal_levels hQ i K b)
    (final_autonomous hQ i) (final_autonomous hQ i)
    (final_chords_finite hQ i) (final_chords_finite hQ i)
    (key (Physical i) (hQ 0 i).2.2.2.2.1 K)

/-- The ordinary-to-canonical-incoming comparison transports only along
the actual seed identity, retaining complete original endpoint paths. -/
theorem ordinary_to_incoming_original_forest_class_conservation
    (P : OrdinaryStageFamily G φ ordinaryAxes H aL) (s : Finset E)
    (K : CompactContinuationFamily (P.data s) (Physical (s,false)))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b
      G.vertexConstraint (Y (s,false)).support := by
  have key : ∀ A : StripData (sphereProductForm (Dart E)), Q.data 0 (s,false) = A →
      ∀ Kf : CompactContinuationFamily (P.data s) A,
        CompactSelectedBubbleWindowsFor Kf b G.vertexConstraint (edgeStage s) := by
    intro A hA Kf
    subst hA
    exact ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s 0 true Kf b
  have hWindows : CompactSelectedBubbleWindowsFor K b
      G.vertexConstraint (Y (s,false)).support := by
    rw [compact_false_image_upper_support edge hR s]
    exact key (Physical (s,false)) (hQ 0 (s,false)).2.2.2.2.1 K
  exact compact_original_forest_class_conservation_for K b
    (ordinaryToCyl_levels P s (physicalEnd_of_hQ hQ (s,false)) K b)
    (ordinary_autonomous_incoming P s)
    (cylCompact_autonomous (Physical (s,false)) (s,false) (physicalEnd_of_hQ hQ (s,false)))
    (ordinary_chords_finite_incoming P s) (physical_chords_finite hQ (s,false))
    hWindows

/-- The canonical-incoming-to-ordinary comparison with its original
orientation and the same literal incoming image label. -/
theorem incoming_to_ordinary_original_forest_class_conservation
    (P : OrdinaryStageFamily G φ ordinaryAxes H aL) (s : Finset E)
    (K : CompactContinuationFamily (Physical (s,false)) (P.data s))
    (b : HilbertParameters) :
    CompactOriginalForestClassConservationFor K b
      G.vertexConstraint (Y (s,false)).support := by
  have key : ∀ A : StripData (sphereProductForm (Dart E)), Q.data 0 (s,false) = A →
      ∀ Kf : CompactContinuationFamily A (P.data s),
        CompactSelectedBubbleWindowsFor Kf b G.vertexConstraint (edgeStage s) := by
    intro A hA Kf
    subst hA
    exact ordinary_retained_false_physical_bubble_windows G φ edge hR P hQ s 0 false Kf b
  have hWindows : CompactSelectedBubbleWindowsFor K b
      G.vertexConstraint (Y (s,false)).support := by
    rw [compact_false_image_upper_support edge hR s]
    exact key (Physical (s,false)) (hQ 0 (s,false)).2.2.2.2.1 K
  exact compact_original_forest_class_conservation_for K b
    (cylToOrdinary_levels P s (physicalEnd_of_hQ hQ (s,false)) K b)
    (cylCompact_autonomous (Physical (s,false)) (s,false) (physicalEnd_of_hQ hQ (s,false)))
    (ordinary_autonomous_incoming P s)
    (physical_chords_finite hQ (s,false)) (ordinary_chords_finite_incoming P s)
    hWindows

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.ordinary_compact_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.ordinary_compact_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selected_compact_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selected_compact_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.ordinary_to_selected_incoming_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.ordinary_to_selected_incoming_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selected_incoming_to_ordinary_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selected_incoming_to_ordinary_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compact_physical_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_physical_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compact_final_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_final_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.ordinary_to_incoming_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.ordinary_to_incoming_original_forest_class_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.incoming_to_ordinary_original_forest_class_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.incoming_to_ordinary_original_forest_class_conservation
