module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget

/-! The exact autonomous endpoint of each charged native level is fixed
by its position to the left or right of the retained zero-shift centre. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
  {F : ContinuationCentreFamily Pred N}

local notation "R2" => (ℝ × ℝ)

/-- The positive flag is determined by the actual order, not chosen
independently for an escaping profile. -/
def canonicalOrderedLevelSign (S : OrderedCentreRefinement F) (i : Fin (N + 1)) : Bool :=
  decide (S.zeroIndex < i)


omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The autonomous endpoint recorded by a native profile is forced by its
actual position relative to the unchanged central level. -/
theorem ordered_native_profile_sign
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F)
    {i : Fin (N + 1)} (hi : i ≠ S.zeroIndex)
    {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → M}
    {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile (ends positive) (left positive) (right positive) (target positive)
      u S.subsequence (S.centre i) positive δ B χ Z v Q R) :
    positive = decide (S.zeroIndex < i) := by
  classical
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have hc := S.negative_collar hneg
    cases positive with
    | false => simp [not_lt_of_gt hneg]
    | true => exact (hc.not_tendsto disjoint_atBot_atTop h.escape).elim
  · have hc := S.positive_collar hpos
    cases positive with
    | true => simp [hpos]
    | false => exact (hc.not_tendsto disjoint_atTop_atBot h.escape).elim

/-- Same native packets and whole-energy terms, with every endpoint
relabelled by its proven canonical side of the zero-shift central level. -/
def OrderedCanonicalLevelEnergyBudget
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) (δ B χ : ℝ) (vc : R2 → M) : Prop :=
  ∃ (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
    (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → M)
    (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
    (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ),
    (∀ i : {i : Fin (N + 1) // i ≠ S.zeroIndex}, NativeEscapingProfile (ends (canonicalOrderedLevelSign S i))
      (left (canonicalOrderedLevelSign S i)) (right (canonicalOrderedLevelSign S i))
      (target (canonicalOrderedLevelSign S i)) u S.subsequence (S.centre i)
        (canonicalOrderedLevelSign S i) δ B χ (Z i) (v i) (Q i) (R i)) ∧
    IntegrableOn (continuationLimitDensity D vc) closedStrip ∧
    (∀ i : {i : Fin (N + 1) // i ≠ S.zeroIndex}, IntegrableOn
      (continuationLimitDensity (ContinuationData.ofStripData (ends (canonicalOrderedLevelSign S i)))
        (v i ∘ Complex.equivRealProdCLM.symm)) closedStrip) ∧
    (∫ q in closedStrip, continuationLimitDensity D vc q) +
      (∑ i : {i : Fin (N + 1) // i ≠ S.zeroIndex}, ∫ q in closedStrip,
        continuationLimitDensity (ContinuationData.ofStripData (ends (canonicalOrderedLevelSign S i)))
          (v i ∘ Complex.equivRealProdCLM.symm) q) ≤ B

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Canonical signs do not require new profiles or a further subsequence:
only the contradiction between opposite escape directions is used. -/
theorem ordered_native_energy_budget_canonical_signs
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) {δ B χ : ℝ} {vc : R2 → M}
    (hBudget : OrderedNativeLevelEnergyBudget ends left right target u S δ B χ vc) :
    OrderedCanonicalLevelEnergyBudget ends left right target u S δ B χ vc := by
  classical
  obtain ⟨positive,Z,v,Q,R,hProf,hInt,hInts,hSum⟩ := hBudget
  have hp : positive = fun i : {i : Fin (N + 1) // i ≠ S.zeroIndex} ↦ canonicalOrderedLevelSign S i := by
    funext i
    exact ordered_native_profile_sign ends left right target u S i.2 (hProf i)
  rw [hp] at hProf hInts hSum
  exact ⟨Z,v,Q,R,hProf,hInt,hInts,hSum⟩

/-- The checked selected ordered energy-budget theorem has the exact
negative and positive endpoint data required by the paper's order. -/
theorem selected_ordered_native_energy_budget_canonical_signs (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) {δ δc B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hProfiles : ∀ i, i ≠ S.zeroIndex →
      NativeChargedEscapingProfile ends left right target u δ B χ S.subsequence (S.centre i))
    (hB : ∀ n, (u n).energy ≤ B) :
    OrderedCanonicalLevelEnergyBudget ends left right target u S δ B χ vc :=
  ordered_native_energy_budget_canonical_signs ends left right target u S
    (selected_ordered_native_energy_budget hf ends left right target u S hCentral hProfiles hB)

/-- The selected ordered-core construction has the canonical endpoint
budget without changing any part of its retained data or residual theorem. -/
theorem ordered_continuation_core_with_canonical_energy_budget (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {χ δ δc B : ℝ} (hχ : 0 < χ) (hB : ∀ n, (u n).energy ≤ B)
    (hCentral : ∀ (σ : ℕ → ℕ), StrictMono σ →
      BoundedCentralContinuationLevel (u ∘ σ) δc B)
    (hRealize : RealizeAnyNativeWindow u
      (NativeChargedEscapingProfile ends left right target u δ B χ)) :
    ∃ (N : ℕ)
      (F : ContinuationCentreFamily
        (NativeChargedEscapingProfile ends left right target u δ B χ) N)
      (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → M),
      (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
      (∀ i, i ≠ S.zeroIndex →
        NativeChargedEscapingProfile ends left right target u δ B χ
          S.subsequence (S.centre i)) ∧
      (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
        ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
      OrderedCanonicalLevelEnergyBudget ends left right target u S δ B χ vc := by
  obtain ⟨N,F,S,Zc,vc,hCost,hC,hProfiles,hResidual,hBudget⟩ :=
    ordered_continuation_core_with_native_energy_budget hf ends left right target u hχ hB hCentral hRealize
  exact ⟨N,F,S,Zc,vc,hCost,hC,hProfiles,hResidual,
    ordered_native_energy_budget_canonical_signs ends left right target u S hBudget⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_native_profile_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_native_profile_sign


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_native_energy_budget_canonical_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_native_energy_budget_canonical_signs

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_ordered_native_energy_budget_canonical_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_ordered_native_energy_budget_canonical_signs


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_continuation_core_with_canonical_energy_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_continuation_core_with_canonical_energy_budget
