module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedSelectedCompact
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-! Specializations of ordered ordinary continuation levels to the actual
compact brane pairs. These always keep a single literal lower and upper
label: a nontrivial Hamiltonian transport must first be pulled back to such
a pair, not treated as an arbitrary moving-track compact family. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 JainFirst.Analysis NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 400000

section FixedLabels

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "I" => sphereProductModel (Dart E)

/-- The ordered central and escaping-level conclusion for the very same
member, written directly with its fixed geometric labels and full chords. -/
def CompactOrderedContinuationLevelsFor
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        CompactOrderedContinuationLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ

/-- Literal set equality is the only transport applied to the full input
and output chords or any part of the ordered compactification. -/
theorem compact_selected_ordered_of_fixed_labels
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (lower upper : BraneData I X)
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    [CompactSpace lower.carrier] [CompactSpace upper.carrier]
    (hj₀ : (compactAll_sphereForm_nondegenerate E).IsLagrangianEmbedding lower.model lower.embedding)
    (hj₁ : (compactAll_sphereForm_nondegenerate E).IsLagrangianEmbedding upper.model upper.embedding)
    {L₀ L₁ : Set X} (hr₀ : lower.support = L₀) (hr₁ : upper.support = L₁)
    (hFinite : ∀ positive : Bool, Finite (HamiltonianChord (if positive then Ppos else Pneg) L₀ L₁))
    (hGap : ∃ η > 0, ∀ positive : Bool,
      CompactNativeTailCost (if positive then Ppos else Pneg) L₀ L₁ η) :
    CompactOrderedContinuationLevelsFor F b L₀ L₁ := by
  subst L₀ L₁
  exact compact_selected_ordered_continuation_levels F b hj₀ hj₁
    (isCompact_range hj₀.isImmersion.contMDiff.continuous).isClosed
    (isCompact_range hj₁.isImmersion.contMDiff.continuous).isClosed hFinite hGap

end FixedLabels

section Paper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- Every required fixed ordinary-stage comparison (including the
protected empty stage) inherits ordered levels from its actual member
data. No finiteness or analytic energy gap is assumed by the application. -/
theorem ordinary_stage_ordered_compact_continuation_levels
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b G.vertexConstraint (edgeStage s) := by
  let U := nativeStageBrane s
  let _ : (B₀).model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold (B₀).model ∞ (B₀).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : CompactSpace (B₀).carrier := inferInstanceAs (CompactSpace (V → TrineLevel))
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeStageBrane_valid s).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier s))
  have hFin (positive : Bool) : Finite (HamiltonianChord (if positive then P₁.data s else P₀.data s)
      G.vertexConstraint (edgeStage s)) := by
    cases positive with
    | false => exact chordFiniteness G φ a₀ H₀ aL₀ P₀ s
    | true => exact chordFiniteness G φ a₁ H₁ aL₁ P₁ s
  exact compact_selected_ordered_of_fixed_labels F b B₀ U
    (graphLagrangianObligation G φ Floer.V2.Label.vertex) (nativeStageParam_isLagrangianEmbedding s)
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) hFin
    (ordinary_stage_compact_signed_tail_energy_gap G φ P₀ P₁ s)

/-- Two ordinary members of the same selected family agree in their
physical Hamiltonian on every stage, including the protected exceptions. -/
theorem ordinary_stage_same_family_hamiltonian
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E) :
    (P₀.data s).hamiltonian = (P₁.data s).hamiltonian := by
  by_cases h₀ : s = ∅
  · subst s
    rw [P₀.base,P₁.base]
  by_cases h₁ : s = Finset.univ ∧ FinalDisjoint G
  · obtain ⟨rfl,hDis⟩ := h₁
    apply ContMDiffMap.ext
    intro q
    exact (P₀.final_zero hDis q.1 q.2).trans (P₁.final_zero hDis q.1 q.2).symm
  · exact (P₀.height s ⟨h₀,h₁⟩).trans (P₁.height s ⟨h₀,h₁⟩).symm

/-- Two ordinary members at the same actually selected datum also have
ordered levels in their shared final-time frame, with full original
chords carried by the exact Hamiltonian chord equivalences. -/
theorem ordinary_stage_ordered_compact_final_levels
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b (chordFinalLower (P₀.data s) G.vertexConstraint) (edgeStage s) := by
  let L := chordFinalLowerBrane (P₀.data s) B₀
  let U := nativeStageBrane s
  let _ : L.model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold L.model ∞ L.carrier := inferInstanceAs
    (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  let _ : CompactSpace L.carrier := inferInstanceAs (CompactSpace (V → TrineLevel))
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeStageBrane_valid s).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier s))
  have hrL : L.support = chordFinalLower (P₀.data s) G.vertexConstraint := by
    change (chordFinalLowerBrane (P₀.data s) B₀).support = _
    have hG : (B₀).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
    rw [chordFinalLowerBrane_support, hG]
  have hSame : chordFinalLower (P₀.data s) G.vertexConstraint =
      chordFinalLower (P₁.data s) G.vertexConstraint := by
    change chordFlow (P₀.data s) 0 1 '' G.vertexConstraint = chordFlow (P₁.data s) 0 1 '' G.vertexConstraint
    rw [chordFlow_eq_of_hamiltonian (ordinary_stage_same_family_hamiltonian G φ P₀ P₁ s)]
  have hF (P : OrdinaryStageFamily G φ a H aL) :
      Finite (HamiltonianChord (chordFinalFrameData (P.data s) hΩ)
        (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s)) := by
    let _ := chordFiniteness G φ a H aL P s
    exact Finite.of_equiv _ (chordFinalFrameChordEquiv (P.data s) hΩ)
  obtain ⟨η₀,hη₀,_,hNeg⟩ := ordinary_stage_compact_tail_energy_gap G φ P₀ s
  obtain ⟨η₁,hη₁,_,hPos⟩ := ordinary_stage_compact_tail_energy_gap G φ P₁ s
  rw [← hSame] at hPos
  apply compact_selected_ordered_of_fixed_labels F b L U
    (chordFlowForward_lagrangianEmbedding (P₀.data s) hΩ
      (graphLagrangianObligation G φ Floer.V2.Label.vertex))
    (nativeStageParam_isLagrangianEmbedding s) hrL (nativeStageBrane_support s)
  · intro positive
    cases positive with
    | false => exact hF P₀
    | true => rw [hSame]; exact hF P₁
  · exact ⟨min η₀ η₁,lt_min hη₀ hη₁,compact_signed_tail_cost_of_two hNeg hPos⟩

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

/-- The selected retained perturbations leave the exact Hamiltonian
time-one lower image unchanged for every compact original endpoint. -/
theorem retained_compact_final_lower_eq_moved
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p : HilbertParameters) (i : Finset E × Bool) :
    chordFinalLower (Q.data p i) G.vertexConstraint = Moved := by
  rw [originalMovedLower_eq_finalLower G hRef upper hUpper a i]
  change chordFlow (Q.data p i) 0 1 '' G.vertexConstraint =
    chordFlow (originalHeightData hRef upper hUpper a i) 0 1 '' G.vertexConstraint
  rw [chordFlow_eq_of_hamiltonian (hQ p i).1]

/-- At each literal retained compact image brane, the original Hamiltonian
and time-one moved carriers both have finite full chords, not just finite
endpoints or a stationary subcarrier. -/
theorem retained_compact_image_full_chords_finite
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p : HilbertParameters) (i : Finset E × Bool) :
    Finite (HamiltonianChord (Q.data p i) G.vertexConstraint (Uend i).support) ∧
    Finite (HamiltonianChord (chordFinalFrameData (Q.data p i) hΩ) Moved (Uend i).support) := by
  have hF : Finite (HamiltonianChord (Q.data p i) G.vertexConstraint (Uend i).support) :=
    (hQ p i).2.2.2.2.2.2.1
  refine ⟨hF,?_⟩
  rw [← retained_compact_final_lower_eq_moved G φ edge hR hQ p i]
  let _ := hF
  exact Finite.of_equiv _ (chordFinalFrameChordEquiv (Q.data p i) hΩ)

/-- The actual original Hamiltonian problem on any compact image brane,
including the literal outgoing image, has ordered levels for two retained
members on this fixed pair. -/
theorem retained_compact_image_ordered_physical_levels
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b G.vertexConstraint (Uend i).support := by
  let U := Uend i
  let _ : (B₀).model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold (B₀).model ∞ (B₀).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : CompactSpace (B₀).carrier := inferInstanceAs (CompactSpace (V → TrineLevel))
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeTraceEndStageBrane_valid hR _ edge i).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier i.1))
  have hFin (positive : Bool) : Finite (HamiltonianChord
      (if positive then Q.data p₁ i else Q.data p₀ i) G.vertexConstraint U.support) := by
    cases positive with
    | false => exact (retained_compact_image_full_chords_finite G φ edge hR hQ p₀ i).1
    | true => exact (retained_compact_image_full_chords_finite G φ edge hR hQ p₁ i).1
  obtain ⟨η₀,hη₀,hNeg,_⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p₀ i
  obtain ⟨η₁,hη₁,hPos,_⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p₁ i
  exact compact_selected_ordered_of_fixed_labels F b B₀ U
    (graphLagrangianObligation G φ Floer.V2.Label.vertex)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR _ edge i)
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl hFin
    ⟨min η₀ η₁,lt_min hη₀ hη₁,compact_signed_tail_cost_of_two hNeg hPos⟩

/-- The same compact image comparison in the actual final-time frame.
The time-one moved lower label is literal and shared, and the full-strip
gap and finite full chords are read in this frame, not imported by
silently suppressing the physical Hamiltonian. -/
theorem retained_compact_image_ordered_final_levels
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b Moved (Uend i).support := by
  let L := chordFinalLowerBrane (Q.data p₀ i) B₀
  let U := Uend i
  let _ : L.model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold L.model ∞ L.carrier := inferInstanceAs
    (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  let _ : CompactSpace L.carrier := inferInstanceAs (CompactSpace (V → TrineLevel))
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeTraceEndStageBrane_valid hR _ edge i).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier i.1))
  have hrL : L.support = Moved := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    exact retained_compact_final_lower_eq_moved G φ edge hR hQ p₀ i
  have hFin (positive : Bool) : Finite (HamiltonianChord
      (if positive then chordFinalFrameData (Q.data p₁ i) hΩ
        else chordFinalFrameData (Q.data p₀ i) hΩ) Moved U.support) := by
    cases positive with
    | false => exact (retained_compact_image_full_chords_finite G φ edge hR hQ p₀ i).2
    | true => exact (retained_compact_image_full_chords_finite G φ edge hR hQ p₁ i).2
  obtain ⟨η₀,hη₀,_,hNeg⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p₀ i
  obtain ⟨η₁,hη₁,_,hPos⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p₁ i
  rw [retained_compact_final_lower_eq_moved G φ edge hR hQ p₀ i] at hNeg
  rw [retained_compact_final_lower_eq_moved G φ edge hR hQ p₁ i] at hPos
  exact compact_selected_ordered_of_fixed_labels F b L U
    (chordFlowForward_lagrangianEmbedding (Q.data p₀ i) hΩ
      (graphLagrangianObligation G φ Floer.V2.Label.vertex))
    (nativeTraceEndStageParam_isLagrangianEmbedding hR _ edge i) hrL rfl hFin
    ⟨min η₀ η₁,lt_min hη₀ hη₁,compact_signed_tail_cost_of_two hNeg hPos⟩

/-- The selected true image brane contains the entire literal outgoing
sphere in original dart coordinates, including its poles. -/
theorem compact_outgoing_image_upper_support (s : Finset E) :
    (Uend (insert edge s,true)).support = nativeTraceOutgoingStage R s edge := by
  change range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8))
    edge (insert edge s,true)) = _
  exact range_nativeTraceEndStageParam_outgoing hR _ edge s

/-- The literal outgoing compact comparison, on its true physical image
support with the original fixed lower graph and original Hamiltonian. -/
theorem retained_outgoing_compact_ordered_physical_levels
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (s : Finset E)
    (F : CompactContinuationFamily (Q.data p₀ (insert edge s,true))
      (Q.data p₁ (insert edge s,true))) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b G.vertexConstraint (nativeTraceOutgoingStage R s edge) := by
  rw [← compact_outgoing_image_upper_support edge hR s]
  exact retained_compact_image_ordered_physical_levels G φ edge hR hQ p₀ p₁ _ F b

/-- The literal outgoing compact comparison in its actual common moved
lower graph, with the original final-time equation at both ends. -/
theorem retained_outgoing_compact_ordered_final_levels
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ (insert edge s,true)) hΩ)
      (chordFinalFrameData (Q.data p₁ (insert edge s,true)) hΩ)) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b Moved (nativeTraceOutgoingStage R s edge) := by
  rw [← compact_outgoing_image_upper_support edge hR s]
  exact retained_compact_image_ordered_final_levels G φ edge hR hQ p₀ p₁ _ F b

/-- The false compact image index is the literal ordinary-stage upper
label, not merely an equivalent chord carrier. -/
theorem compact_false_image_upper_support (s : Finset E) :
    (Uend (s,false)).support = edgeStage s := by
  change range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (s,false)) = _
  exact range_nativeStageParam s

/-- The actual original Hamiltonian comparison between an ordinary stage
and the retained compact member of its unchanged false-index brane,
in either longitudinal direction. -/
theorem ordinary_retained_false_ordered_physical_levels
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactOrderedContinuationLevelsFor F b G.vertexConstraint (edgeStage s) := by
  let U := nativeStageBrane s
  let _ : (B₀).model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold (B₀).model ∞ (B₀).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : CompactSpace (B₀).carrier := inferInstanceAs (CompactSpace (V → TrineLevel))
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeStageBrane_valid s).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier s))
  have hs := compact_false_image_upper_support edge hR s
  have hFinO := chordFiniteness G φ aOrd H aL P s
  have hFinI := (retained_compact_image_full_chords_finite G φ edge hR hQ p (s,false)).1
  rw [hs] at hFinI
  obtain ⟨ηo,hηo,hOrd,_⟩ := ordinary_stage_compact_tail_energy_gap G φ P s
  obtain ⟨ηi,hηi,hImage,_⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p (s,false)
  rw [hs] at hImage
  apply compact_selected_ordered_of_fixed_labels F b B₀ U
    (graphLagrangianObligation G φ Floer.V2.Label.vertex) (nativeStageParam_isLagrangianEmbedding s)
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s)
  · intro positive
    cases forward <;> cases positive
    · exact hFinI
    · exact hFinO
    · exact hFinO
    · exact hFinI
  · cases forward with
    | false =>
      exact ⟨min ηi ηo,lt_min hηi hηo,compact_signed_tail_cost_of_two hImage hOrd⟩
    | true =>
      exact ⟨min ηo ηi,lt_min hηo hηi,compact_signed_tail_cost_of_two hOrd hImage⟩

/-- On an ordinary height stage using the same actual selected axes,
the final-time lower graph literally agrees with the retained one.
No equality is asserted for the two protected exceptional branches. -/
theorem ordinary_stage_height_final_lower_eq_moved
    {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a H aL)
    (s : Finset E) (hs : HeightStage G s) :
    chordFinalLower (P.data s) G.vertexConstraint = Moved := by
  rw [originalMovedLower_eq_finalLower G hRef upper hUpper a (s,false)]
  change chordFlow (P.data s) 0 1 '' G.vertexConstraint =
    chordFlow (originalHeightData hRef upper hUpper a (s,false)) 0 1 '' G.vertexConstraint
  have hh : (P.data s).hamiltonian = (originalHeightData hRef upper hUpper a (s,false)).hamiltonian :=
    (P.height s hs).trans rfl
  rw [chordFlow_eq_of_hamiltonian hh]

/-- If the ordinary physical datum and retained compact comparison have
the same time-one lower image, their actual final-time equations may be
compared on that single fixed pair. The equality is required literally;
it does not assert fixed-boundary passage for two different moved labels. -/
theorem ordinary_retained_false_ordered_final_levels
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
    CompactOrderedContinuationLevelsFor F b Moved (edgeStage s) := by
  let L := chordFinalLowerBrane (P.data s) B₀
  let U := nativeStageBrane s
  let _ : L.model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  let _ : IsManifold L.model ∞ L.carrier := inferInstanceAs
    (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  let _ : CompactSpace L.carrier := inferInstanceAs (CompactSpace (V → TrineLevel))
  let _ : U.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold U.model ∞ U.carrier := (nativeStageBrane_valid s).1
  let _ : CompactSpace U.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier s))
  have hrL : L.support = Moved := by
    change (chordFinalLowerBrane (P.data s) B₀).support = Moved
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    exact hMoved
  have hs := compact_false_image_upper_support edge hR s
  have hFinO : Finite (HamiltonianChord (chordFinalFrameData (P.data s) hΩ) Moved (edgeStage s)) := by
    rw [← hMoved]
    let _ := chordFiniteness G φ aOrd H aL P s
    exact Finite.of_equiv _ (chordFinalFrameChordEquiv (P.data s) hΩ)
  have hFinI := (retained_compact_image_full_chords_finite G φ edge hR hQ p (s,false)).2
  rw [hs] at hFinI
  obtain ⟨ηo,hηo,_,hOrd⟩ := ordinary_stage_compact_tail_energy_gap G φ P s
  obtain ⟨ηi,hηi,_,hImage⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p (s,false)
  rw [hMoved] at hOrd
  rw [hs,retained_compact_final_lower_eq_moved G φ edge hR hQ p (s,false)] at hImage
  apply compact_selected_ordered_of_fixed_labels F b L U
    (chordFlowForward_lagrangianEmbedding (P.data s) hΩ
      (graphLagrangianObligation G φ Floer.V2.Label.vertex))
    (nativeStageParam_isLagrangianEmbedding s) hrL (nativeStageBrane_support s)
  · intro positive
    cases forward <;> cases positive
    · exact hFinI
    · exact hFinO
    · exact hFinO
    · exact hFinI
  · cases forward with
    | false =>
      exact ⟨min ηi ηo,lt_min hηi hηo,compact_signed_tail_cost_of_two hImage hOrd⟩
    | true =>
      exact ⟨min ηo ηi,lt_min hηo hηi,compact_signed_tail_cost_of_two hOrd hImage⟩

end Paper

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_ordered_of_fixed_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_ordered_of_fixed_labels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_ordered_compact_continuation_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_ordered_compact_continuation_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_final_lower_eq_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_final_lower_eq_moved

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_full_chords_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_full_chords_finite

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_ordered_physical_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_ordered_physical_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_ordered_final_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_compact_image_ordered_final_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_false_image_upper_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_false_image_upper_support

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_retained_false_ordered_physical_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_retained_false_ordered_physical_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_retained_false_ordered_final_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_retained_false_ordered_final_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_height_final_lower_eq_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_height_final_lower_eq_moved

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_outgoing_image_upper_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_outgoing_image_upper_support

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_outgoing_compact_ordered_physical_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_outgoing_compact_ordered_physical_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_outgoing_compact_ordered_final_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_outgoing_compact_ordered_final_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_same_family_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_same_family_hamiltonian

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_ordered_compact_final_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordinary_stage_ordered_compact_final_levels
