module

public import JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevels
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-! Apply exact compact removal to the actual paper geometries. The
certificates are the selected vertex/stage, true image, or literal
time-one transported branes, not new Lagrangian hypotheses. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.CylindricalEndData
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 350000

section Geometry

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Verified compact geometric data of one exact brane label. -/
def CompactRemovalBraneAt (L : Set X) : Prop :=
  ∃ (B : BraneData I X) (hM : IsManifold B.model ∞ B.carrier),
    B.model.Boundaryless ∧ CompactSpace B.carrier ∧
    (letI := hM; (hΩ).isNondegenerate.IsLagrangianEmbedding B.model B.embedding) ∧ B.support = L

/-- The existing compact geometry of these exact supports discharges
the final fixed-boundary hypotheses. -/
theorem compact_selected_removed_levels_of_branes
    {Pneg Ppos : StripData Ω} {F : CompactContinuationFamily (E := E) Pneg Ppos}
    {b : HilbertParameters} {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (h : CompactOrderedPunctureRemovalLevelsFor F b L₀ L₁) :
    CompactRemovedOrderedLevelsFor F b L₀ L₁ := by
  obtain ⟨L,hML,hBL,hCL,hLagL,hrL⟩ := hL
  obtain ⟨U,hMU,hBU,hCU,hLagU,hrU⟩ := hU
  let _ := hML
  let _ := hMU
  let _ := hBL
  let _ := hBU
  let _ := hCL
  let _ := hCU
  have hClosedL : IsClosed L₀ := by
    rw [← hrL]
    exact (isCompact_range hLagL.isImmersion.contMDiff.continuous).isClosed
  have hClosedU : IsClosed L₁ := by
    rw [← hrU]
    exact (isCompact_range hLagU.isImmersion.contMDiff.continuous).isClosed
  exact compact_selected_removed_ordered_levels hLagL hLagU hrL hrU hClosedL hClosedU h

/-- The exact ordinary upper stage in its compact graph coordinates. -/
theorem compact_removal_branes_ordinary_upper [DecidableEq E] (s : Finset E) :
    CompactRemovalBraneAt (edgeStage s) := by
  refine ⟨nativeStageBrane s,(nativeStageBrane_valid s).1,?_,?_,?_,nativeStageBrane_support s⟩
  · exact inferInstanceAs (nativeStageModel s).Boundaryless
  · exact inferInstanceAs (CompactSpace (NativeStageCarrier s))
  · exact nativeStageParam_isLagrangianEmbedding s

end Geometry

section Paper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

omit [DecidableEq E] in
include φ in
/-- The exact original lower vertex graph. -/
theorem compact_removal_branes_vertex :
    CompactRemovalBraneAt G.vertexConstraint := by
  refine ⟨B₀,(Floer.V4.graphBranes_valid G φ _).1,?_,?_,?_,
    graphBranes_support G φ Floer.V2.Label.vertex⟩
  · exact inferInstanceAs (nativeVertexModel V).Boundaryless
  · exact inferInstanceAs (CompactSpace (V → TrineLevel))
  · exact graphLagrangianObligation G φ Floer.V2.Label.vertex

omit [DecidableEq E] in
include φ in
/-- The exact time-one transport, including when the datum is the
selected compact image Hamiltonian and the support is the common moved graph. -/
theorem compact_removal_branes_final_vertex (P : StripData Ω) :
    CompactRemovalBraneAt (chordFinalLower P G.vertexConstraint) := by
  let L := chordFinalLowerBrane P B₀
  have hG : (B₀).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have hR : L.support = chordFinalLower P G.vertexConstraint := by
    change (chordFinalLowerBrane P B₀).support = _
    rw [chordFinalLowerBrane_support,hG]
  refine ⟨L,?_,?_,?_,?_,hR⟩
  · exact inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  · exact inferInstanceAs (nativeVertexModel V).Boundaryless
  · exact inferInstanceAs (CompactSpace (V → TrineLevel))
  · exact chordFlowForward_lagrangianEmbedding P hΩ (graphLagrangianObligation G φ Floer.V2.Label.vertex)

/-- All compact ordinary-stage concentration points are removed on the
original selected physical pair. -/
theorem ordinary_stage_compact_removed_levels
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactRemovedOrderedLevelsFor F b G.vertexConstraint (edgeStage s) :=
  compact_selected_removed_levels_of_branes (compact_removal_branes_vertex G φ)
    (compact_removal_branes_ordinary_upper s) (ordinary_stage_compact_puncture_removal_inputs G φ P₀ P₁ s F b)

/-- The same result on the actual common selected ordinary final-time pair. -/
theorem ordinary_stage_compact_final_removed_levels
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactRemovedOrderedLevelsFor F b (chordFinalLower (P₀.data s) G.vertexConstraint) (edgeStage s) :=
  compact_selected_removed_levels_of_branes (compact_removal_branes_final_vertex G φ (P₀.data s))
    (compact_removal_branes_ordinary_upper s)
    (ordinary_stage_compact_final_puncture_removal_inputs G φ P₀ P₁ s F b)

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

/-- The selected upper image label, including its complete true outgoing
sphere and all unchanged remaining factors. -/
theorem compact_removal_branes_image_upper (i : Finset E × Bool) :
    CompactRemovalBraneAt (Uend i).support := by
  refine ⟨Uend i,(nativeTraceEndStageBrane_valid hR _ edge i).1,?_,?_,?_,rfl⟩
  · exact inferInstanceAs (nativeStageModel i.1).Boundaryless
  · exact inferInstanceAs (CompactSpace (NativeStageCarrier i.1))
  · exact nativeTraceEndStageParam_isLagrangianEmbedding hR _ edge i

/-- Complete removal for the selected original Hamiltonian on the
literal physical compact image comparison. -/
theorem retained_compact_image_physical_removed_levels
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactRemovedOrderedLevelsFor F b G.vertexConstraint (Uend i).support :=
  compact_selected_removed_levels_of_branes (compact_removal_branes_vertex G φ)
    (compact_removal_branes_image_upper edge hR i)
    (retained_compact_image_physical_puncture_removal_inputs G φ edge hR hQ p₀ p₁ i F b)

/-- Complete removal on the literal moved-lower compact image pair. -/
theorem retained_compact_image_final_removed_levels
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactRemovedOrderedLevelsFor F b Moved (Uend i).support := by
  have hL := compact_removal_branes_final_vertex G φ (Q.data p₀ i)
  rw [retained_compact_final_lower_eq_moved G φ edge hR hQ p₀ i] at hL
  exact compact_selected_removed_levels_of_branes hL (compact_removal_branes_image_upper edge hR i)
    (retained_compact_image_final_puncture_removal_inputs G φ edge hR hQ p₀ p₁ i F b)

/-- Complete removal for both directions of the supported mixed
comparison at its literal original ordinary upper label. -/
theorem ordinary_retained_false_physical_removed_levels
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactRemovedOrderedLevelsFor F b G.vertexConstraint (edgeStage s) :=
  compact_selected_removed_levels_of_branes (compact_removal_branes_vertex G φ)
    (compact_removal_branes_ordinary_upper s)
    (ordinary_retained_false_physical_puncture_removal_inputs G φ edge hR P hQ s p forward F b)

/-- Complete removal for the mixed final-time pair when the moved lower
supports are literally the same; the selected common height case gives
precisely this equality. -/
theorem ordinary_retained_false_final_removed_levels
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
    CompactRemovedOrderedLevelsFor F b Moved (edgeStage s) := by
  have hL := compact_removal_branes_final_vertex G φ (P.data s)
  rw [hMoved] at hL
  exact compact_selected_removed_levels_of_branes hL (compact_removal_branes_ordinary_upper s)
    (ordinary_retained_false_final_puncture_removal_inputs G φ edge hR P hQ s p forward hMoved F b)

end Paper

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_selected_removed_levels_of_branes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_selected_removed_levels_of_branes

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_ordinary_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_ordinary_upper

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_vertex

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_final_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_final_vertex

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_removed_levels

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_final_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_final_removed_levels

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_image_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_removal_branes_image_upper

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_physical_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_physical_removed_levels

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_final_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_final_removed_levels

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_physical_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_physical_removed_levels

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_final_removed_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_final_removed_levels
