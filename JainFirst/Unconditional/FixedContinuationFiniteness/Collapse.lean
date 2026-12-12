module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Exhaust
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The matched energy identity at source index zero and nonnegative level indices force equality. Every autonomous level of index zero is stationary, so the central strip carries the whole energy. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

  {ends : Bool → StripData form} {lo hi target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
  {S : OrderedCentreRefinement F} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → M}
  (C : MatchedLevelChain ends lo hi target u S δc δe B χ Zc vc)

/-- The state index at each actual level is read with the same weight. -/
theorem zero_indices (hf : form.IsNondegenerate)
    (k : Fin (N+1) → ℤ) (hn : ∀ i, 0 ≤ k i)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 ((∑ i, levelEnergy C i) - Real.pi * ((∑ i, k i) : ℤ)))) :
    ∀ i, k i = 0 := by
  have h := level_sum_le_limit C hf hE
  have hsum : (∑ i, k i) ≤ 0 := by
    by_contra! hpos
    have hp : (0 : ℝ) < ((∑ i, k i) : ℤ) := by exact_mod_cast hpos
    exact (sub_lt_self _ (mul_pos Real.pi_pos hp)).not_ge h
  intro i
  exact le_antisymm ((Finset.single_le_sum (f := k) (fun j _ ↦ hn j)
    (Finset.mem_univ i)).trans hsum) (hn i)

/-- The hypothesis on index-zero escaping limits is applied before ruling out any
of the original centres, even ones that might record concentration. -/
theorem energy_at_center (hf : form.IsNondegenerate)
    (k : Fin (N+1) → ℤ) (hn : ∀ i, 0 ≤ k i)
    (hstat : ∀ i (hi : i ≠ S.zeroIndex), k i = 0 → (C.level ⟨i,hi⟩).strip.energy = 0)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 ((∑ i, levelEnergy C i) - Real.pi * ((∑ i, k i) : ℤ)))) :
    Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy) := by
  have hk := zero_indices C hf k hn hE
  have hsum : (∑ i, levelEnergy C i) = C.central.strip.energy := by
    rw [Finset.sum_eq_single S.zeroIndex]
    · simp [levelEnergy]
    · intro i _ hi
      simpa only [levelEnergy,dite_eq_right hi] using hstat i hi (hk i)
    · simp
  simpa only [hsum,hk,Finset.sum_const_zero,Int.cast_zero,mul_zero,sub_zero] using hE

theorem unbroken_paths (hf : form.IsNondegenerate) (hχ : 0 < χ)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy))
    (hm : C.Matched) :
    C.central.outChord.val = output ∧ C.central.inChord.val = input := by
  have h := no_escaping_level C hf hχ hE
  constructor
  · have hh := hm.1
    rw [MatchedLevelChain.outPath,dite_eq_left (h 0)] at hh
    exact hh
  · have hh := hm.2.1
    rw [MatchedLevelChain.inPath,dite_eq_left (h (Fin.last N))] at hh
    exact hh

end JainFirst.Unconditional.FixedContinuationFiniteness
