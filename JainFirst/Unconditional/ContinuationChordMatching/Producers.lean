module

public import JainFirst.Unconditional.ContinuationChordMatching.Paper
public import JainFirst.Unconditional.ContinuationChordMatching.Energy

/-!
# The published ordered-levels outputs, matched

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

`paperLevelsMatch` (Paper.lean) is stated for every witness of the ordered-levels output of every required
problem. Here it is composed with the producers' published family statements of `continuation-maps--ordered-levels`
for all nine constructors: the published existential (thresholds and witnesses) is returned together with the
matched chain FOR THE SAME witnesses, with no hypothesis beyond the problem's own data. The composition of the
per-witness statement `CompactLevelsMatch` (a compact branch of `paperLevelsMatch`, with the same discharges) with
a producer statement is `matchedFor_of_levelsMatch`.

* `ordinary_matchedOrderedLevelsFor`: constructor `ordinary`, through
  `ordinary_stage_ordered_compact_continuation_levels`.
* `selectedCompact_matchedOrderedLevelsFor`: constructor `selectedCompact`, through
  `retained_compact_image_ordered_physical_levels`.
* `ordinaryToSelectedIncoming_matchedOrderedLevelsFor`, `selectedIncomingToOrdinary_matchedOrderedLevelsFor`:
  the two mixed selected constructors, through `ordinary_retained_false_ordered_physical_levels`, in the
  producers' label `edgeStage s` (equal to `(Y (s, false)).support`, `compact_false_image_upper_support`).
* `selectedMoving_matchedOrderedLevelsFor`: constructor `selectedMoving`, through
  `retained_cylindrical_ordered_levels`.
* `compactPhysical_matchedOrderedLevelsFor`, `compactFinal_matchedOrderedLevelsFor`,
  `ordinaryToIncoming_matchedOrderedLevelsFor`, `incomingToOrdinary_matchedOrderedLevelsFor`: the constructors
  with the literal end data `originalHeightData … i` / `originalFinalData … i`. The published producers cover
  them at the member `p = 0`, through the published field `Q.data 0 i = originalHeightData … i` of `EndMembers`:
  `retained_compact_image_ordered_physical_levels` and `retained_compact_image_ordered_final_levels` at
  `p₀ = p₁ = 0` (the latter with the published equality `retained_compact_final_lower_eq_moved` of the moved
  lower label), and `ordinary_retained_false_ordered_physical_levels` at `p = 0` in both directions (label
  `edgeStage s = (Y (s, false)).support`, `compact_false_image_upper_support`). These producer statements in the
  literal end data are `compactPhysical_orderedLevelsFor`, `compactFinal_orderedLevelsFor`,
  `ordinaryToIncoming_orderedLevelsFor`, `incomingToOrdinary_orderedLevelsFor`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Ω" => sphereProductForm (Dart E)

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ}

/-- **Composition of a per-witness matching statement with a producer statement.** The matching statement
`CompactLevelsMatch` of a compact member (a compact branch of `paperLevelsMatch`) and the producers' family
statement `CompactOrderedContinuationLevelsFor` of the same member and labels give the matched family statement,
with the producers' thresholds and, for every bounded-energy sequence, the producers' witnesses. -/
theorem matchedFor_of_levelsMatch {Pneg Ppos : StripData Ω}
    (Kf : CompactContinuationFamily (E := E) Pneg Ppos) (b : Λ) {L₀ L₁ : Set (Dart E → UnitSphere)}
    (hM : CompactLevelsMatch Kf b L₀ L₁) (hP : CompactOrderedContinuationLevelsFor Kf b L₀ L₁) :
    CompactMatchedOrderedLevelsFor Kf b L₀ L₁ := by
  obtain ⟨δc, hδc, δe, hδe, χ, hχ, hG⟩ := hP
  refine ⟨δc, hδc, δe, hδe, χ, hχ, ?_⟩
  intro input output u B hB
  obtain ⟨N, Fam, S, Zc, vc, hCost, hCentral, hProf, hres, hBudget⟩ := hG u hB
  exact ⟨N, Fam, S, Zc, vc, hCost, hCentral, hProf, hres, hBudget,
    hM u hB S hCentral hres hBudget⟩

/-- **Constructor `ordinary`: the published ordered levels, matched.** -/
theorem ordinary_matchedOrderedLevelsFor (Pm Pp : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Pm.data s) (Pp.data s)) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (edgeStage s) :=
  compactMatchedOrderedLevelsFor_of_ordered Kf b (compact_removal_branes_vertex G φ)
    (compact_removal_branes_ordinary_upper s) (ordinary_levels Pm Pp s Kf b)
    (ordinary_autonomous Pm s) (ordinary_autonomous Pp s)
    (chordFiniteness G φ ordinaryAxes F aL Pm s) (chordFiniteness G φ ordinaryAxes F aL Pp s)
    (ordinary_stage_ordered_compact_continuation_levels G φ Pm Pp s Kf b)

include hQ in
/-- **Constructor `selectedCompact`: the published ordered levels, matched.** -/
theorem selectedCompact_matchedOrderedLevelsFor (pminus pplus : Λ) (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (Y i).support :=
  compactMatchedOrderedLevelsFor_of_ordered Kf b (compact_removal_branes_vertex G φ)
    (compact_removal_branes_image_upper edge hR i)
    (cylCompact_levels i (hQ pminus i).2.2.2.2.2.1 (hQ pplus i).2.2.2.2.2.1 Kf b)
    (cylCompact_autonomous (Q.data pminus i) i (hQ pminus i).2.2.2.2.2.1)
    (cylCompact_autonomous (Q.data pplus i) i (hQ pplus i).2.2.2.2.2.1)
    (selected_chords_finite hQ pminus i) (selected_chords_finite hQ pplus i)
    (retained_compact_image_ordered_physical_levels G φ edge hR hQ pminus pplus i Kf b)

include hQ in
/-- **Constructor `ordinaryToSelectedIncoming`, in the producers' label `edgeStage s`: the published ordered
levels, matched.** -/
theorem ordinaryToSelectedIncoming_matchedOrderedLevelsFor
    (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
    (Kf : CompactContinuationFamily (P.data s) (Q.data p (s, false))) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (edgeStage s) := by
  have hS := compact_false_image_upper_support edge hR s
  have hLLC := ordinaryToCyl_levels P s (hQ p (s, false)).2.2.2.2.2.1 Kf b
  have hLLP := cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1
  have hFinP := selected_chords_finite hQ p (s, false)
  rw [hS] at hLLC hLLP hFinP
  have hU := compact_removal_branes_image_upper edge hR (s, false)
  rw [hS] at hU
  exact compactMatchedOrderedLevelsFor_of_ordered Kf b (compact_removal_branes_vertex G φ) hU hLLC
    (ordinary_autonomous P s) hLLP (chordFiniteness G φ ordinaryAxes F aL P s) hFinP
    (ordinary_retained_false_ordered_physical_levels G φ edge hR P hQ s p true Kf b)

include hQ in
/-- **Constructor `selectedIncomingToOrdinary`, in the producers' label `edgeStage s`: the published ordered
levels, matched.** -/
theorem selectedIncomingToOrdinary_matchedOrderedLevelsFor
    (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E) (p : Λ)
    (Kf : CompactContinuationFamily (Q.data p (s, false)) (P.data s)) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (edgeStage s) := by
  have hS := compact_false_image_upper_support edge hR s
  have hLLC := cylToOrdinary_levels P s (hQ p (s, false)).2.2.2.2.2.1 Kf b
  have hLLN := cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1
  have hFinN := selected_chords_finite hQ p (s, false)
  rw [hS] at hLLC hLLN hFinN
  have hU := compact_removal_branes_image_upper edge hR (s, false)
  rw [hS] at hU
  exact compactMatchedOrderedLevelsFor_of_ordered Kf b (compact_removal_branes_vertex G φ) hU hLLC
    hLLN (ordinary_autonomous P s) hFinN (chordFiniteness G φ ordinaryAxes F aL P s)
    (ordinary_retained_false_ordered_physical_levels G φ edge hR P hQ s p false Kf b)

/-- The matched form of the producers' statement `retained_cylindrical_ordered_levels` for one selected
moving member. -/
def CylindricalMatchedOrderedLevelsFor (s : Finset E) (p b : Λ) {forward : Bool}
    (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s b) forward) (c : Λ) : Prop :=
  ∃ (δc δe χ : ℝ), 0 < δc ∧ 0 < δe ∧ 0 < χ ∧
    ∀ {i : HamiltonianChord (retainedData hQ W p s b) (Track forward chordFinish)
        (upperBrane edge hR s).support}
      {o : HamiltonianChord (retainedData hQ W p s b) (Track forward chordStart)
        (upperBrane edge hR s).support}
      (u : ℕ → ContinuationStrip (K.family.data c) (Track forward)
        (fun _ ↦ (upperBrane edge hR s).support) i.val o.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        CylindricalMatchedOrderedLevels hQ W s p b K c u δc δe B χ

/-- **Constructor `selectedMoving`: the published ordered levels, matched.** -/
theorem selectedMoving_matchedOrderedLevelsFor (s : Finset E) (he : edge ∉ s) (p b : Λ)
    (forward : Bool)
    (K : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s b) forward) (c : Λ) :
    CylindricalMatchedOrderedLevelsFor hQ W s p b K c := by
  obtain ⟨δc, δe, χ, hδc, hδe, hχ, hGiven⟩ := retained_cylindrical_ordered_levels hQ W s p b K c he
  refine ⟨δc, δe, χ, hδc, hδe, hχ, ?_⟩
  intro i o u B hB
  exact cylindricalMatchedOrderedLevels_of_ordered hQ W s p b K c he
    (selectedMoving_levels hQ W s he p b forward K c)
    (selectedMoving_autonomous hQ W s he p b forward K) u hB (hGiven u hB)

/-! ## The constructors with literal end data

The producers' statements apply at the member `p = 0` after the published field `Q.data 0 i = Physical i` of
`EndMembers`. -/

include hQ in
/-- **Producer statement for constructor `compactPhysical`**, in its literal end data `Physical i`:
`retained_compact_image_ordered_physical_levels` at `p₀ = p₁ = 0`. -/
theorem compactPhysical_orderedLevelsFor (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Physical i) (Physical i)) (b : Λ) :
    CompactOrderedContinuationLevelsFor Kf b G.vertexConstraint (Y i).support := by
  have key : ∀ (A : StripData Ω), Q.data 0 i = A → ∀ K : CompactContinuationFamily A A,
      CompactOrderedContinuationLevelsFor K b G.vertexConstraint (Y i).support := by
    intro A hA K
    subst hA
    exact retained_compact_image_ordered_physical_levels G φ edge hR hQ 0 0 i K b
  exact key (Physical i) (hQ 0 i).2.2.2.2.1 Kf

include hQ in
/-- **Producer statement for constructor `compactFinal`**, in its literal end data `Final i`:
`retained_compact_image_ordered_final_levels` at `p₀ = p₁ = 0`, with the published equality
`retained_compact_final_lower_eq_moved` of the moved lower label. -/
theorem compactFinal_orderedLevelsFor (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Final i) (Final i)) (b : Λ) :
    CompactOrderedContinuationLevelsFor Kf b (chordFinalLower (Physical i) G.vertexConstraint)
      (Y i).support := by
  have hM := retained_compact_final_lower_eq_moved G φ edge hR hQ 0 i
  have key : ∀ (A : StripData Ω), Q.data 0 i = A →
      ∀ K : CompactContinuationFamily (chordFinalFrameData A hσ) (chordFinalFrameData A hσ),
      CompactOrderedContinuationLevelsFor K b (chordFinalLower A G.vertexConstraint) (Y i).support := by
    intro A hA K
    subst hA
    rw [hM]
    exact retained_compact_image_ordered_final_levels G φ edge hR hQ 0 0 i K b
  exact key (Physical i) (hQ 0 i).2.2.2.2.1 Kf

include hQ in
/-- **Producer statement for constructor `ordinaryToIncoming`**, in its literal end data:
`ordinary_retained_false_ordered_physical_levels` at `p = 0`, forward, with the label
`edgeStage s = (Y (s, false)).support` (`compact_false_image_upper_support`). -/
theorem ordinaryToIncoming_orderedLevelsFor (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (P.data s) (Physical (s, false))) (b : Λ) :
    CompactOrderedContinuationLevelsFor Kf b G.vertexConstraint (Y (s, false)).support := by
  have key : ∀ (A : StripData Ω), Q.data 0 (s, false) = A →
      ∀ K : CompactContinuationFamily (P.data s) A,
      CompactOrderedContinuationLevelsFor K b G.vertexConstraint (edgeStage s) := by
    intro A hA K
    subst hA
    exact ordinary_retained_false_ordered_physical_levels G φ edge hR P hQ s 0 true K b
  rw [compact_false_image_upper_support edge hR s]
  exact key (Physical (s, false)) (hQ 0 (s, false)).2.2.2.2.1 Kf

include hQ in
/-- **Producer statement for constructor `incomingToOrdinary`**, in its literal end data:
`ordinary_retained_false_ordered_physical_levels` at `p = 0`, backward, with the label
`edgeStage s = (Y (s, false)).support` (`compact_false_image_upper_support`). -/
theorem incomingToOrdinary_orderedLevelsFor (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Physical (s, false)) (P.data s)) (b : Λ) :
    CompactOrderedContinuationLevelsFor Kf b G.vertexConstraint (Y (s, false)).support := by
  have key : ∀ (A : StripData Ω), Q.data 0 (s, false) = A →
      ∀ K : CompactContinuationFamily A (P.data s),
      CompactOrderedContinuationLevelsFor K b G.vertexConstraint (edgeStage s) := by
    intro A hA K
    subst hA
    exact ordinary_retained_false_ordered_physical_levels G φ edge hR P hQ s 0 false K b
  rw [compact_false_image_upper_support edge hR s]
  exact key (Physical (s, false)) (hQ 0 (s, false)).2.2.2.2.1 Kf

include hQ in
/-- **Constructor `compactPhysical`: the published ordered levels, matched** (the `compactPhysical` branch of
`paperLevelsMatch` composed with `compactPhysical_orderedLevelsFor`). -/
theorem compactPhysical_matchedOrderedLevelsFor (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Physical i) (Physical i)) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (Y i).support :=
  matchedFor_of_levelsMatch Kf b
    (compactLevelsMatch Kf b (compact_removal_branes_vertex G φ)
      (compact_removal_branes_image_upper edge hR i)
      (cylCompact_levels i (physicalEnd_of_hQ hQ i) (physicalEnd_of_hQ hQ i) Kf b)
      (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
      (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
      (physical_chords_finite hQ i) (physical_chords_finite hQ i))
    (compactPhysical_orderedLevelsFor hQ i Kf b)

include hQ in
/-- **Constructor `compactFinal`: the published ordered levels, matched** (the `compactFinal` branch of
`paperLevelsMatch` composed with `compactFinal_orderedLevelsFor`). -/
theorem compactFinal_matchedOrderedLevelsFor (i : Finset E × Bool)
    (Kf : CompactContinuationFamily (Final i) (Final i)) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b (chordFinalLower (Physical i) G.vertexConstraint)
      (Y i).support :=
  matchedFor_of_levelsMatch Kf b
    (compactLevelsMatch Kf b (compact_removal_branes_final_vertex G φ (Physical i))
      (compact_removal_branes_image_upper edge hR i) (compactFinal_levels hQ i Kf b)
      (final_autonomous hQ i) (final_autonomous hQ i)
      (final_chords_finite hQ i) (final_chords_finite hQ i))
    (compactFinal_orderedLevelsFor hQ i Kf b)

include hQ in
/-- **Constructor `ordinaryToIncoming`: the published ordered levels, matched** (the `ordinaryToIncoming`
branch of `paperLevelsMatch` composed with `ordinaryToIncoming_orderedLevelsFor`). -/
theorem ordinaryToIncoming_matchedOrderedLevelsFor (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (P.data s) (Physical (s, false))) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (Y (s, false)).support :=
  matchedFor_of_levelsMatch Kf b
    (compactLevelsMatch Kf b (compact_removal_branes_vertex G φ)
      (compact_removal_branes_image_upper edge hR (s, false))
      (ordinaryToCyl_levels P s (physicalEnd_of_hQ hQ (s, false)) Kf b)
      (ordinary_autonomous_incoming P s)
      (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
      (ordinary_chords_finite_incoming P s) (physical_chords_finite hQ (s, false)))
    (ordinaryToIncoming_orderedLevelsFor hQ P s Kf b)

include hQ in
/-- **Constructor `incomingToOrdinary`: the published ordered levels, matched** (the `incomingToOrdinary`
branch of `paperLevelsMatch` composed with `incomingToOrdinary_orderedLevelsFor`). -/
theorem incomingToOrdinary_matchedOrderedLevelsFor (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) (Kf : CompactContinuationFamily (Physical (s, false)) (P.data s)) (b : Λ) :
    CompactMatchedOrderedLevelsFor Kf b G.vertexConstraint (Y (s, false)).support :=
  matchedFor_of_levelsMatch Kf b
    (compactLevelsMatch Kf b (compact_removal_branes_vertex G φ)
      (compact_removal_branes_image_upper edge hR (s, false))
      (cylToOrdinary_levels P s (physicalEnd_of_hQ hQ (s, false)) Kf b)
      (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
      (ordinary_autonomous_incoming P s)
      (physical_chords_finite hQ (s, false)) (ordinary_chords_finite_incoming P s))
    (incomingToOrdinary_orderedLevelsFor hQ P s Kf b)

end JainFirst.Unconditional.ContinuationChordMatching
