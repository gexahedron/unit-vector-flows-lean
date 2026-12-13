module
public import JainFirst.Unconditional.MovingTotalHomotopy.Paths
public import JainFirst.Unconditional.MovingChainMaps.Read
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
public import JainFirst.Unconditional.MovingTotalHomotopy.Punctures
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationToPaperDiscs

public import JainFirst.Unconditional.ContinuationChordMatching.Energy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore

/-! Identify full chord paths and both energies after deleting the stationary levels. -/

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


open JainFirst.Unconditional.MovingEndInverse

open JainFirst.Unconditional.ContinuationLimitUniqueness

theorem single_mass
    (hz : ∀ i, (C.level i).strip.energy = 0)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 (∑ i, levelEnergy C i))) :
    Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 C.central.strip.energy) := by
  have he : ∑ i, levelEnergy C i = C.central.strip.energy := by
    rw [Finset.sum_eq_single_of_mem S.zeroIndex (Finset.mem_univ _)]
    · exact dite_eq_left rfl
    · intro i _ hi
      rw [levelEnergy,dite_eq_right hi]
      exact hz ⟨i,hi⟩
  rwa [he] at hE

theorem two_levels (hm : C.Matched) (j : {i // i ≠ S.zeroIndex})
    (hz : ∀ i : Fin (N+1), ∀ hi : i ≠ S.zeroIndex, i ≠ j.val → (C.level ⟨i,hi⟩).strip.energy = 0)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 (∑ i, levelEnergy C i))) :
    Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 (C.central.strip.energy + (C.level j).strip.energy)) ∧
    (if (C.level j).sign then
      C.central.outChord.val = output ∧ C.central.inChord.val = (C.level j).outChord.val ∧
        (C.level j).inChord.val = input
    else
      (C.level j).outChord.val = output ∧ (C.level j).inChord.val = C.central.outChord.val ∧
        C.central.inChord.val = input) := by
  let X : Fin (N+1) → Layer form := fun i ↦
    if hi : i = S.zeroIndex then bundle C.central.strip 0 0 0
    else bundle (C.level ⟨i,hi⟩).strip.toContinuation 0 0 0
  have hco (i : Fin (N+1)) :
      (X i).output = C.outPath i ∧ (X i).input = C.inPath i ∧ (X i).strip.energy = levelEnergy C i := by
    by_cases hi : i = S.zeroIndex
    · have hxi : X i = bundle C.central.strip 0 0 0 := dite_eq_left hi
      rw [hxi, MatchedLevelChain.outPath, MatchedLevelChain.inPath, levelEnergy,
        dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
      exact ⟨rfl,rfl,rfl⟩
    · have hxi : X i = bundle (C.level ⟨i,hi⟩).strip.toContinuation 0 0 0 := dite_eq_right hi
      rw [hxi, MatchedLevelChain.outPath, MatchedLevelChain.inPath, levelEnergy,
        dite_eq_right hi, dite_eq_right hi, dite_eq_right hi]
      exact ⟨rfl,rfl,rfl⟩
  have hfit : Fits X input output :=
    ⟨(hco 0).1.trans hm.1,(hco _).2.1.trans hm.2.1,fun i ↦
      (hco _).2.1.trans ((hm.2.2 i).trans (hco _).1.symm)⟩
  have h0 (i : Fin (N+1)) (hi : i ≠ S.zeroIndex) (hj : i ≠ j.val) :
      (X i).strip.energy = 0 := by
    rw [(hco i).2.2,levelEnergy,dite_eq_right hi]
    exact hz i hi hj
  have hcen : X S.zeroIndex = bundle C.central.strip 0 0 0 := dite_eq_left rfl
  have hlev : X j.val = bundle (C.level j).strip.toContinuation 0 0 0 := dite_eq_right j.property
  constructor
  · have eq := pair_energy X S.zeroIndex j.val j.property.symm h0
    rw [hcen,hlev] at eq
    have ha : ∑ i, (X i).strip.energy = ∑ i, levelEnergy C i :=
      Finset.sum_congr rfl fun i _ ↦ (hco i).2.2
    rw [← ha,eq] at hE
    exact hE
  · by_cases h : S.zeroIndex < j.val
    · have hp := pair_paths X hfit h h0
      rw [hcen,hlev] at hp
      rw [ite_eq_left ((C.level_sign j).trans (decide_eq_true h))]
      exact hp
    · have hp := pair_paths X hfit (lt_of_le_of_ne (le_of_not_gt h) j.property)
        (fun i hi hj ↦ h0 i hj hi)
      rw [hcen,hlev] at hp
      have hj : (C.level j).sign ≠ true :=
        fun hh ↦ h (of_decide_eq_true ((C.level_sign j).symm.trans hh))
      rw [ite_eq_right hj]
      exact hp

end JainFirst.Unconditional.FixedContinuationFiniteness
