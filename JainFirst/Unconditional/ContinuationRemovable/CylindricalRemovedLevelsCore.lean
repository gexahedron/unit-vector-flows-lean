module

public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome

/-! Assemble the same selected ordered puncture packets into whole smooth
native levels without choosing a different subsequence, concentration set,
end sign, carrier, or energy ledger. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer EquationPassage ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}

local notation "R2" => (ℝ × ℝ)

/-- The same profiles come with their filled maps, and their exact
physical energy sum, now read on the whole closed strip. The original
punctures remain recorded for later bubble and class work. -/
def OrderedFilledPunctureLevels
    (ends : Bool → StripData form) (lo hi target : Bool → Set M) (Kc : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) (δ B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → M) : Prop :=
  ∃ wc : R2 → M,
    NativePunctureRemovalOutcome D (lower ∘ stripParameter) (upper ∘ stripParameter)
      Kc (physicalPunctures Zc) vc wc ∧
    ∃ (sign : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
      (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
      (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → M)
      (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
      (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ)
      (w : {i : Fin (N + 1) // i ≠ S.zeroIndex} → R2 → M),
      (∀ i, NativeEscapingProfile (ends (sign i)) (lo (sign i)) (hi (sign i)) (target (sign i))
        u S.subsequence (S.centre i) (sign i) δ B χ (Z i) (v i) (Q i) (R i) ∧
        NativePunctureRemovalOutcome (ContinuationData.ofStripData (ends (sign i)))
          (fun _ ↦ lo (sign i)) (fun _ ↦ hi (sign i)) (target (sign i)) (Z i) (realRead (v i)) (w i)) ∧
      (∫ q in closedStrip, localContinuationDensity D wc q) +
        (∑ i, ∫ q in closedStrip,
          localContinuationDensity (ContinuationData.ofStripData (ends (sign i))) (w i) q) ≤ B

variable [FiniteDimensional ℝ E]

/-- Fill only the selected maps at their recorded punctures. There is
no new extraction and no estimate on missing bubble energy: point filling
preserves the original energy of each selected limit exactly. -/
theorem fill_ordered_native_puncture_packets
    (hω : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M) (Kc : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) {δ B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hPackets : OrderedPunctureRemovalPackets ends lo hi target Kc u S δ B χ Zc vc)
    (hCentralGerms : ∀ p : (physicalPunctures Zc : Set R2),
      NativePunctureRemovalGerm D (lower ∘ stripParameter) (upper ∘ stripParameter) Kc vc p.1)
    (hEndGerms : ∀ positive : Bool, ∀ {Z : Finset R2} {v : R2 → M},
      NativePunctureRemovalInput (ContinuationData.ofStripData (ends positive))
        (fun _ ↦ lo positive) (fun _ ↦ hi positive) (target positive) Z v →
      ∀ p : (Z : Set R2), NativePunctureRemovalGerm (ContinuationData.ofStripData (ends positive))
        (fun _ ↦ lo positive) (fun _ ↦ hi positive) (target positive) v p.1) :
    OrderedFilledPunctureLevels ends lo hi target Kc u S δ B χ Zc vc := by
  classical
  obtain ⟨hCentral,sign,Z,v,Q,R,hEnd,hBudget⟩ := hPackets
  obtain ⟨wc,hFillC⟩ := exists_native_puncture_removal_outcome hω hCentral hCentralGerms
  choose w hFill using fun i ↦
    exists_native_puncture_removal_outcome hω (hEnd i).2 (hEndGerms (sign i) (hEnd i).2)
  refine ⟨wc,hFillC,sign,Z,v,Q,R,w,fun i ↦ ⟨(hEnd i).1,hFill i⟩,?_⟩
  rw [hFillC.energy_eq_punctured]
  simp_rw [fun i ↦ (hFill i).energy_eq_punctured]
  exact hBudget

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.fill_ordered_native_puncture_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.fill_ordered_native_puncture_packets
