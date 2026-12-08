module

public import JainFirst.Unconditional.ContinuationChordMatching.Chain
public import JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevels
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedSelectedCylinder

/-!
# Matched chains of the selected moving cylindrical continuation problems

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

The selected moving problem (constructor `selectedMoving` of `PaperContinuation`) is a member
`K.family.data c` of the moving-boundary comparison family at the retained cylindrical member
`Aret = retainedData hQ W p s b` (zero Hamiltonian, noncompact ambient), with the moving lower track `Lret`
and the fixed upper brane `Uret`. Its ordered-levels output is the body of
`OrderedNativeSelectedContinuationLevels` (OrderedSelectedCylinder.lean), with the compact region `Bret` of
the selected comparison.

* `cylindrical_exists_matchedLevelChain`: for EVERY witness `(N, Fam, S, Zc, vc)` of that body, the matched
  chain of completed levels exists for those very objects. The removal is applied to the same witnesses
  (`retained_cylindrical_ordered_puncture_removal_packets`, `retained_cylindrical_fill_ordered_puncture_packets`).
* `CylindricalMatchedOrderedLevels` / `cylindricalMatchedOrderedLevels_of_ordered`: the published existential
  with the matched chain added inside it, for the same witnesses.

The two hypotheses besides the extraction output are the chord-end statements of the member and of the
autonomous end datum at its two literal end labels (action `continuation-maps--central-level-chord-ends`). All
other properties are discharged from the retained geometry: the producers' escaping-limit theorem
`retained_cylindrical_escaping_limits`, the exact rays `selected_cylindrical_exact_endpoint_ray`, finiteness of
the chords `retained_cylindrical_tail_finite_chords`, and the compactness of `Bret`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

section Cylinder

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

/-- **Selected moving problems: the matched chain of every ordered-levels witness.** For the member
`K.family.data c`, every bounded-energy sequence `u` between complete chords `o` (at `-∞`) and `i` (at `+∞`),
and every witness `S`, `Zc`, `vc` of the ordered-levels output (`hCentral`, `hres`, `hBudget`), the completed
levels of exactly these objects form a matched chain between the original outer chords. -/
theorem cylindrical_exists_matchedLevelChain (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    (hLLC : LimitLevelsComplete (K.family.data c) Lret (fun _ ↦ Uret) Aret Aret (Lret chordStart)
      Uret (Lret chordFinish) Uret)
    (hLLE : ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret) Aret Aret
      (Lret (if positive then chordFinish else chordStart)) Uret
      (Lret (if positive then chordFinish else chordStart)) Uret)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B) {N : ℕ}
    {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N}
    (S : OrderedCentreRefinement Fam) {Zc : Finset ℂ} {vc : R2 → Target}
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hres : ∀ V' : Set R2, IsCompact V' → V' ⊆ Floer.closedStrip → ∀ a' : ℕ → ℝ,
      (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a' n)) atTop (𝓝 0))
    (hBudget : OrderedNativeLevelEnergyBudget (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δe B χ vc) :
    ∃ C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ Zc vc, C.Matched := by
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  have hPackets := retained_cylindrical_ordered_puncture_removal_packets hQ W s p b K c u S
    hCentral hBudget
  have hFilled := retained_cylindrical_fill_ordered_puncture_packets hQ W s p b K c u S hPackets
  refine exists_matchedLevelChain hf (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
    (fun _ ↦ Bret) hLLC hLLE
    (fun _ ↦ NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB) (fun positive ↦ ?_)
    (rN := 0) (rP := 1) ?_ ?_
    (fun positive ↦ retained_cylindrical_tail_finite_chords hQ W s p b K he positive)
    ⟨o, rfl⟩ ⟨i, rfl⟩ u hB S hCentral hres hFilled
  · obtain ⟨δ, hδ, h⟩ := retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c
      positive
    refine ⟨δ, hδ, ?_⟩
    intro w a' ha A hA
    obtain ⟨σ, Z, v, hσ, -, -, hconc, hlim⟩ := h hδ le_rfl w a' ha hA
    exact ⟨σ, Z, v, hσ, hconc, hlim⟩
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a Aret
      forward K c false
  · simpa using selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR WB s a Aret
      forward K c true

/-- **The ordered-levels output of a selected moving sequence, matched.** The body of
`OrderedNativeSelectedContinuationLevels` with, for the same witnesses, a matched chain of completed levels. -/
def CylindricalMatchedOrderedLevels (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (δc δe B χ : ℝ) : Prop :=
  ∃ (N : ℕ) (Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N)
    (S : OrderedCentreRefinement Fam) (Zc : Finset ℂ) (vc : R2 → Target),
    (N : ℝ) * χ ≤ B ∧
    OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
    OrderedNativeLevelEnergyBudget (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δe B χ vc ∧
    (∀ V' : Set R2, IsCompact V' → V' ⊆ Floer.closedStrip →
      ∀ a' : ℕ → ℝ, (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a' n)) atTop
          (𝓝 0)) ∧
    ∃ C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ Zc vc, C.Matched

/-- **The same witnesses, matched.** Every witness of the published ordered-levels output of a selected
moving sequence carries the matched chain of its completed levels. -/
theorem cylindricalMatchedOrderedLevels_of_ordered (K : CylFamily) (c : HilbertParameters)
    (he : edge ∉ s)
    (hLLC : LimitLevelsComplete (K.family.data c) Lret (fun _ ↦ Uret) Aret Aret (Lret chordStart)
      Uret (Lret chordFinish) Uret)
    (hLLE : ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret) Aret Aret
      (Lret (if positive then chordFinish else chordStart)) Uret
      (Lret (if positive then chordFinish else chordStart)) Uret)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (h : OrderedNativeSelectedContinuationLevels (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δc δe B χ) :
    CylindricalMatchedOrderedLevels hQ W s p b K c u δc δe B χ := by
  obtain ⟨N, Fam, S, Zc, vc, hCost, hCentral, hBudget, hres⟩ := h
  exact ⟨N, Fam, S, Zc, vc, hCost, hCentral, hBudget, hres,
    cylindrical_exists_matchedLevelChain hQ W s p b K c he hLLC hLLE u hB S hCentral hres hBudget⟩

/-- **The matching statement for one selected moving member**: every bounded-energy sequence between
complete chords and every witness of its ordered-levels output carry a matched chain of completed levels. -/
def CylindricalLevelsMatch (K : CylFamily) (c : HilbertParameters) : Prop :=
  ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ}, (∀ n, (u n).energy ≤ B) →
    ∀ {N : ℕ} {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N}
      (S : OrderedCentreRefinement Fam) {Zc : Finset ℂ} {vc : R2 → Target},
      OrderedCentralLevelOn u S.subsequence δc B Zc vc →
      (∀ V' : Set R2, IsCompact V' → V' ⊆ Floer.closedStrip → ∀ a' : ℕ → ℝ,
        (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a' n)) atTop
          (𝓝 0)) →
      OrderedNativeLevelEnergyBudget (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) u S δe B χ vc →
      ∃ C : MatchedLevelChain (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) u S δc δe B χ Zc vc, C.Matched

/-- `CylindricalLevelsMatch` from the chord-end statements of the member and of the end datum. -/
theorem cylindricalLevelsMatch (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    (hLLC : LimitLevelsComplete (K.family.data c) Lret (fun _ ↦ Uret) Aret Aret (Lret chordStart)
      Uret (Lret chordFinish) Uret)
    (hLLE : ∀ positive : Bool, LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret) Aret Aret
      (Lret (if positive then chordFinish else chordStart)) Uret
      (Lret (if positive then chordFinish else chordStart)) Uret) :
    CylindricalLevelsMatch hQ W s p b K c := by
  intro i o u δc δe B χ hB N Fam S Zc vc hCentral hres hBudget
  exact cylindrical_exists_matchedLevelChain hQ W s p b K c he hLLC hLLE u hB S hCentral hres hBudget

end Cylinder

end JainFirst.Unconditional.ContinuationChordMatching
