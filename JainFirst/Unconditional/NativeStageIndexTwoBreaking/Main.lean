module

public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Index
public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles
public import JainFirst.Pairwise.NativeSelectedStageRegularIsolation

/-!
# Actual proper-stage index-two breaking on the retained selection

Every supplied concentration-free ordered selection for an original
nonstationary index-two sequence gives exactly one index-two strip or two
index-one strips.  The levels are the supplied filled profiles, with the
same full chords, weight, subsequence and translation centres.  In the
two-level case each actual native translation-quotient point is isolated.

This establishes the strip-level, concentration-free branch.  It does not
construct a compactification, native building atlas, or boundary collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeStageIndexTwoBreaking

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients JainFirst.NativeInterface.V2
open OrdinaryStage OrderedLevels SelectedWeight SelectedSection StageRegularity
open JainFirst.Pairwise.NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

private theorem retained_index_eq_of_chord_transport
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output input' output' : mixedStageChord G (P.data stage) stage}
    (v : Strip (P.data stage) input output) (w : Strip (P.data stage) input' output')
    (hInput : input = input') (hOutput : output = output') (hSame : HEq v w) :
    (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index =
      (fderiv ℝ (selectedSection G φ P hw hs w).chart.sectionMap 0).index := by
  cases hInput
  cases hOutput
  cases eq_of_heq hSame
  rfl

/-- Full chord equality and equality of the actual strips retain the
original selected-section derivative index.  Equality of physical maps
alone is not used to identify selected charts. -/
theorem RetainedProfileBreaking.level_index_eq
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    {u : ℕ → Strip (P.data stage) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ}
    (B : RetainedProfileBreaking G φ P p) (i : Fin B.chain.length) :
    (fderiv ℝ (selectedSection G φ P hw hs (B.chain.level i)).chart.sectionMap 0).index =
      (fderiv ℝ (selectedSection G φ P hw hs
        (p (Fin.cast B.length_eq i)).strip).chart.sectionMap 0).index :=
  retained_index_eq_of_chord_transport G φ P hw hs (B.chain.level i)
    (p (Fin.cast B.length_eq i)).strip (B.input_eq i) (B.output_eq i) (B.level_heq i)

/-- The complete original proper-stage index-two breaking conclusion,
on arbitrary supplied ordered profiles.  All geometric convergence and
the exact one/two-level indices are derived, and the same centres are
exposed in the returned breaking.  No further subsequence is selected. -/
theorem exists_indexTwo_retained_breaking
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n,
      (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage)
      χ u σ c (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ B : RetainedProfileBreaking G φ P p,
      (B.chain.length = 1 ∨ B.chain.length = 2) ∧
      (B.chain.length = 1 → ∀ i,
        (fderiv ℝ (selectedSection G φ P hw hs (B.chain.level i)).chart.sectionMap 0).index = 2) ∧
      (B.chain.length = 2 → ∀ i,
        (fderiv ℝ (selectedSection G φ P hw hs (B.chain.level i)).chart.sectionMap 0).index = 1 ∧
        IsOpen ({(stripPoint (P.data stage) (B.chain.chord i.succ) (B.chain.chord i.castSucc) ⟨B.chain.level i, B.chain.nonstationary i⟩)} :
            Set (Floer.StripModuli (B.chain.chord i.succ) (B.chain.chord i.castSucc)))) := by
  obtain ⟨hEnergy, hN, _, _, hCount, hSingle, hDouble⟩ :=
    profile_index_two_data G φ P hw hRegular hs u hk hu p hLevels hZ
  obtain ⟨B⟩ := exists_retainedProfileBreaking G φ P
    (fun n ↦ (hEnergy n).le) hN p hLevels hZ
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B.length_eq] using hCount
  · intro hOne i
    exact (RetainedProfileBreaking.level_index_eq G φ hw hs B i).trans
      (hSingle (B.length_eq.symm.trans hOne) (Fin.cast B.length_eq i))
  · intro hTwo i
    have hIndex :
        (fderiv ℝ (selectedSection G φ P hw hs (B.chain.level i)).chart.sectionMap 0).index = 1 :=
      (RetainedProfileBreaking.level_index_eq G φ hw hs B i).trans
        (hDouble (B.length_eq.symm.trans hTwo) (Fin.cast B.length_eq i))
    refine ⟨hIndex, ?_⟩
    apply retainedRegular_selectedStage_isolated_of_index_one G φ P hw hRegular hs
      (B.chain.level i) (B.chain.nonstationary i)
    have hDerivative :
        fderiv ℝ (selectedSection G φ P hw hs (B.chain.level i)).chart.sectionMap 0 =
          (selectedSection G φ P hw hs (B.chain.level i)).linearization :=
      (selectedSection G φ P hw hs (B.chain.level i)).hasFDerivAt.fderiv
    rwa [← hDerivative]

end JainFirst.Unconditional.NativeStageIndexTwoBreaking
