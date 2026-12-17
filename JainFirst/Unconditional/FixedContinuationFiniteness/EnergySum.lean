module

public import JainFirst.Unconditional.ContinuationChordMatching.Energy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore

/-! Energy of the same completed levels is bounded by the actual limit of the source energies. This uses every eventual upper bound and never discards the original matching. -/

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

def levelEnergy (i : Fin (N + 1)) : ℝ :=
  if h : i = S.zeroIndex then C.central.strip.energy else (C.level ⟨i,h⟩).strip.energy

private theorem density_eq (D : ContinuationData form) (v : Point → M) :
    continuationLimitDensity D v = localContinuationDensity D v :=
  funext (continuationLimitDensity_eq_native D v)

theorem level_sum_le (hf : form.IsNondegenerate) {A : ℝ}
    (hA : ∀ᶠ n in atTop, (u (S.subsequence n)).energy ≤ A) :
    ∑ i, levelEnergy C i ≤ A := by
  let Z : Fin (N+1) → Finset Point := fun i ↦
    if h : i = S.zeroIndex then physicalPunctures Zc else (C.level ⟨i,h⟩).Z
  let f : Fin (N+1) → Point → ℝ := fun i ↦
    if h : i = S.zeroIndex then continuationLimitDensity D vc
    else continuationLimitDensity (ContinuationData.ofStripData (ends (C.level ⟨i,h⟩).sign))
      (realRead (C.level ⟨i,h⟩).v)
  have he (i : Fin (N+1)) : levelEnergy C i = ∫ z in closedStrip, f i z := by
    by_cases h : i = S.zeroIndex
    · simpa only [levelEnergy,f,dite_eq_left h,density_eq] using C.central.energy_eq
    · simpa only [levelEnergy,f,dite_eq_right h,density_eq] using (C.level ⟨i,h⟩).energy_eq
  have hd (i : Fin (N+1)) (q : Point) (hq : q ∈ openStrip \ (Z i : Set Point)) :
      Tendsto (fun n ↦ continuationDensity D (u (S.subsequence n)).map
        (q + (S.centre i n,0))) atTop (𝓝 (f i q)) := by
    by_cases h : i = S.zeroIndex
    · subst i
      simp only [f,Z,dite_eq_left rfl,S.literal_zero,Prod.mk_zero_zero,add_zero] at hq ⊢
      exact ordered_central_density_readout hf u C.central.level hq
    · simp only [f,Z,dite_eq_right h] at hq ⊢
      have hp := (C.level ⟨i,h⟩).profile
      exact native_escaping_density_readout hf (u ∘ S.subsequence) (S.centre i)
        hp.limit hp.exact_windows hq
  have hs : ∀ i j, i ≠ j → Tendsto (fun n ↦ |S.centre i n - S.centre j n|) atTop atTop :=
    fun i j h ↦ (F.separated (S.order i) (S.order j) (S.order.injective.ne h)).comp
      S.strict.tendsto_atTop
  simp_rw [he]
  exact (sum_entire_continuation_level_energy_le_off_finsets
    (u ∘ S.subsequence) S.centre hs Z hd hA).2.2

theorem level_sum_le_limit (hf : form.IsNondegenerate) {L : ℝ}
    (hL : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 L)) :
    ∑ i, levelEnergy C i ≤ L := by
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  exact ha'.not_ge (level_sum_le C hf (hL.eventually (ge_mem_nhds ha)))

end JainFirst.Unconditional.FixedContinuationFiniteness
