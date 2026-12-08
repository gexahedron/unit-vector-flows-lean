module

public import JainFirst.NativeStripAnalyticEnergyGap
public import JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import JainFirst.Unconditional.CylindricalEndData.Interfaces
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.MixedStageEndWeights

/-! Positive original-energy costs for the retained compact continuation
ends. The analytic gap is applied directly to each selected physical
Hamiltonian. Its final-frame counterpart uses the actual transported
brane and the literal final-frame equation. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.OrderedLevels JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4096

section CompactAnalytic

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Uniform original energy cost for all nonstationary full native strips,
with the constant chosen before the two complete chords. -/
def CompactNativeTailCost (P : StripData Ω) (L₀ L₁ : Set X) (η : ℝ) : Prop :=
  ∀ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
    u.Nonstationary → η ≤ u.energy

/-- On the original sphere product, the compact Hamiltonian analytic gap
uses the actual original chord flow; it does not require the Hamiltonian to
vanish. -/
theorem compact_native_tail_energy_gap
    (P : StripData Ω) (lower upper : BraneData IX X)
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    [CompactSpace lower.carrier] [CompactSpace upper.carrier]
    (hnd : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model)
      P (hΩ).isNondegenerate lower.embedding upper.embedding (chordFlow P 0))
    (hf : Finite (HamiltonianChord P lower.support upper.support)) :
    ∃ η > 0, CompactNativeTailCost P lower.support upper.support η :=
  exists_hamiltonianStrip_analytic_energyGap P
    (sphereProductInclusion_isometry (Dart E))
    (sphereProductInclusion_isImmersion (Dart E)) hΩ hnd hf

/-- One compact-end cost works for both the physical Hamiltonian and its
literal final-frame datum, using the actual transported lower brane and
full chord equivalence. -/
theorem compact_native_tail_energy_gap_physical_and_final
    (P : StripData Ω) (lower upper : BraneData IX X)
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    [CompactSpace lower.carrier] [CompactSpace upper.carrier]
    (hnd : NondegeneratePair (I₀ := lower.model) (I₁ := upper.model)
      P (hΩ).isNondegenerate lower.embedding upper.embedding (chordFlow P 0))
    (hf : Finite (HamiltonianChord P lower.support upper.support)) :
    ∃ η > 0, CompactNativeTailCost P lower.support upper.support η ∧
      CompactNativeTailCost (chordFinalFrameData P hΩ) (chordFinalLower P lower.support) upper.support η := by
  obtain ⟨η,hη,hGap⟩ := compact_native_tail_energy_gap P lower upper hnd hf
  let P' := chordFinalFrameData P hΩ
  let L' := chordFinalLowerBrane P lower
  let _ : L'.model.Boundaryless := inferInstanceAs lower.model.Boundaryless
  let _ : IsManifold L'.model ∞ L'.carrier := inferInstanceAs (IsManifold lower.model ∞ lower.carrier)
  let _ : CompactSpace L'.carrier := inferInstanceAs (CompactSpace lower.carrier)
  have he : L'.support = chordFinalLower P lower.support := chordFinalLowerBrane_support P lower
  have hf' : Finite (HamiltonianChord P' L'.support upper.support) := by
    rw [he]
    let _ := hf
    exact Finite.of_equiv _ (chordFinalFrameChordEquiv P hΩ)
  have heFlow : chordFlow P' 0 = fun _ x ↦ x := by
    funext t x
    apply timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth P' (hΩ).isNondegenerate).of_le (by simp))
    intro t
    unfold chordVectorField
    rw [show (fun y ↦ P'.hamiltonian (t, y)) = fun _ ↦ (0 : ℝ) from rfl,
      SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  have hnd' : NondegeneratePair (I₀ := L'.model) (I₁ := upper.model)
      P' (hΩ).isNondegenerate L'.embedding upper.embedding (chordFlow P' 0) := by
    rw [heFlow]
    exact nondegeneratePair_chordFinalFrame P hΩ lower upper hnd
  obtain ⟨η',hη',hGap'⟩ := compact_native_tail_energy_gap P' L' upper hnd' hf'
  rw [he] at hGap'
  exact ⟨min η η',lt_min hη hη',
    fun i o u hu ↦ (min_le_left _ _).trans (hGap i o u hu),
    fun i o u hu ↦ (min_le_right _ _).trans (hGap' i o u hu)⟩

end CompactAnalytic

section Retained

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- Every actual ordinary-stage endpoint, including the protected base
and the chordless final stage, has a positive native energy cost. Neither
the selected ordinary perturbation nor its Hamiltonian is changed. -/
theorem ordinary_stage_compact_tail_energy_gap
    {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) :
    ∃ η > 0, CompactNativeTailCost (P.data s) G.vertexConstraint (edgeStage s) η ∧
      CompactNativeTailCost (chordFinalFrameData (P.data s) hΩ)
        (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s) η := by
  let B₁ := nativeStageBrane s
  let _ : (B₀).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let _ : CompactSpace (B₀).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let _ : IsManifold (B₀).model ∞ (B₀).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : B₁.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : CompactSpace B₁.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier s))
  let _ : IsManifold B₁.model ∞ B₁.carrier := (nativeStageBrane_valid s).1
  have hL₀ : (B₀).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have hL₁ : B₁.support = edgeStage s := nativeStageBrane_support s
  have hnd := stageNondegenerate G φ a F aL P s
  have hf := chordFiniteness G φ a F aL P s
  rw [← hL₀,← hL₁] at hf ⊢
  exact compact_native_tail_energy_gap_physical_and_final (P.data s) B₀ B₁ hnd hf

variable (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}

local notation "TraceEnd" i:max => nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i

/-- The selected original compact image-end member and its actual final
frame have one positive native autonomous cost. The retained EndMembers
record supplies both exact endpoint transversality and finite full chords. -/
theorem retained_compact_image_tail_energy_gap
    (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
    (p : JainFirst.Analysis.HilbertParameters) (i : Finset E × Bool) :
    ∃ η > 0,
      CompactNativeTailCost (Q.data p i) G.vertexConstraint (TraceEnd i).support η ∧
      CompactNativeTailCost (chordFinalFrameData (Q.data p i) hΩ)
        (chordFinalLower (Q.data p i) G.vertexConstraint) (TraceEnd i).support η := by
  let P := Q.data p i
  let B₁ := TraceEnd i
  let _ : (B₀).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let _ : CompactSpace (B₀).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let _ : IsManifold (B₀).model ∞ (B₀).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : B₁.model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : CompactSpace B₁.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier i.1))
  let _ : IsManifold B₁.model ∞ B₁.carrier := (nativeTraceEndStageBrane_valid hR _ edge i).1
  have hL₀ : (B₀).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have hnd : NondegeneratePair (I₀ := (B₀).model) (I₁ := B₁.model)
      P (hΩ).isNondegenerate (B₀).embedding B₁.embedding (chordFlow P 0) :=
    nondegeneratePair_chordFlow P (hΩ).isNondegenerate (B₀).embedding B₁.embedding
      (graphLagrangianObligation G φ Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR _ edge i)
      (mixedStage_complementary_dimensions G φ i.1).symm (hQ p i).2.2.2.2.2.1
  have hFinite : Finite (HamiltonianChord P (B₀).support B₁.support) := by
    rw [hL₀]
    exact (hQ p i).2.2.2.2.2.2.1
  rw [← hL₀]
  exact compact_native_tail_energy_gap_physical_and_final P B₀ B₁ hnd hFinite

/-- The compact seed has the same positive autonomous cost conclusion
on the paper's literal common moved lower graph, not merely on an
isomorphic chord carrier. -/
theorem original_compact_height_tail_energy_gap
    (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q) (i : Finset E × Bool) :
    ∃ η > 0,
      CompactNativeTailCost (NativeCylindricalOriginalEnds.originalHeightData hRef upper hUpper a i)
        G.vertexConstraint (TraceEnd i).support η ∧
      CompactNativeTailCost (NativeCylindricalOriginalEnds.originalFinalData hRef upper hUpper a i)
        (NativeCylindricalGraph.originalMovedLower G hRef upper hUpper a) (TraceEnd i).support η := by
  rw [NativeCylindricalGraph.originalMovedLower_eq_finalLower G hRef upper hUpper a i]
  have h := retained_compact_image_tail_energy_gap G φ edge hR hQ 0 i
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

end Retained

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_tail_energy_gap_physical_and_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_native_tail_energy_gap_physical_and_final

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_compact_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_compact_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.original_compact_height_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.original_compact_height_tail_energy_gap
