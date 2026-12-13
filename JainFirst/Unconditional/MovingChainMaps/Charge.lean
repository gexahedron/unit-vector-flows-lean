module
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
public import JainFirst.Unconditional.MovingTotalHomotopy.Punctures
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationToPaperDiscs

public import JainFirst.Unconditional.ContinuationChordMatching.Energy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
import all JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all JainFirst.Floer.ContinuationCore

/-! Energy exhaustion leaves no concentration at any of the original centres. -/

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

theorem no_lost_charge (hf : form.IsNondegenerate)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 (∑ i, levelEnergy C i)))
    (j : Fin (N+1)) (z : Point) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ → Set Point) (ht : ∀ r > 0, MeasurableSet (T r))
    (hT : ∀ r > 0, T r ⊆ relativeBall z r)
    (hp : ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ q in T r,
      continuationDensity D (u (S.subsequence n)).map (q + (S.centre j n,0))) : False := by
  classical
  have den (D : ContinuationData form) (v : Point → M) :
      continuationLimitDensity D v = localContinuationDensity D v :=
    funext (continuationLimitDensity_eq_native D v)
  let Z : Fin (N+1) → Finset Point := fun i ↦
    if h : i = S.zeroIndex then physicalPunctures Zc else (C.level ⟨i,h⟩).Z
  let f : Fin (N+1) → Point → ℝ := fun i ↦
    if h : i = S.zeroIndex then continuationLimitDensity D vc
    else continuationLimitDensity (ContinuationData.ofStripData (ends (C.level ⟨i,h⟩).sign))
      (realRead (C.level ⟨i,h⟩).v)
  have he (i : Fin (N+1)) : levelEnergy C i = ∫ z in closedStrip, f i z := by
    by_cases h : i = S.zeroIndex
    · simpa only [levelEnergy,f,dite_eq_left h,den] using C.central.energy_eq
    · simpa only [levelEnergy,f,dite_eq_right h,den] using (C.level ⟨i,h⟩).energy_eq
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
  let total := ∑ k, levelEnergy C k
  have hB := hE.eventually (gt_mem_nhds (show total < total + δ/2 by linarith))
  have hi := (sum_entire_continuation_level_energy_le_off_finsets
    (u ∘ S.subsequence) S.centre hs Z hd (B := total + δ/2) (hB.mono fun _ h ↦ h.le)).1
  have hv : Tendsto (fun m ↦ ∑ k, ∫ q in punctured z m, f k q) atTop (𝓝 total) := by
    have hh := tendsto_finsetSum (Finset.univ : Finset (Fin (N+1))) fun k _ ↦ punctured_limit z (hi k)
    simpa only [total,he] using hh
  have hh : total ≤ total + δ/2 - δ := by
    apply le_of_tendsto hv
    filter_upwards with m
    let r := 1 / ((m:ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    have hw : ∀ q ∈ punctured z m ∪ T r, |q.1| ≤ max ((m:ℝ)+1) (|z.1| + r) := by
      rintro q (hq|hq)
      · exact le_max_of_le_left (abs_le.mpr hq.1.1)
      apply le_max_of_le_right
      have hh := (le_max_left (dist q.1 z.1) (dist q.2 z.2)).trans (mem_ball.mp (hT r hr hq).1).le
      rw [Real.dist_eq] at hh
      have h' := abs_add_le (q.1-z.1) z.1
      rw [sub_add_cancel] at h'
      linarith
    refine charged_window_sum (D := fun _ ↦ D) (lower := fun _ ↦ lower) (upper := fun _ ↦ upper)
      (input := fun _ ↦ input) (output := fun _ ↦ output) (u ∘ S.subsequence) S.centre hs
      (punctured_measurable z m) (ht r hr)
      (punctured_subset z m) (fun _ h ↦ (hT r hr h).2)
      (Disjoint.mono_right (hT r hr) disjoint_sdiff_left) hw
      (e := f) ?_ (hB.mono fun _ hb ↦ hb.le) j (hp r hr)
    intro k
    have hF : ∀ᵐ q : Point ∂volume, q ∉ (Z k : Set Point) :=
      measure_eq_zero_iff_ae_notMem.1 ((Z k).finite_toSet.measure_zero volume)
    apply (ae_restrict_iff' (punctured_measurable z m)).2
    filter_upwards [hF,closedStrip_ae_le_openStrip (punctured_subset z m)] with q hq ho hw
    exact hd k q ⟨ho hw,hq⟩
  linarith

theorem no_level_punctures (hf : form.IsNondegenerate) (hc : 0 < δc) (ht : 0 < δe)
    (hE : Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop (𝓝 (∑ i, levelEnergy C i))) :
    Zc = ∅ ∧ ∀ i, (C.level i).Z = ∅ := by
  classical
  constructor
  · refine Finset.eq_empty_iff_forall_notMem.2 fun z hz ↦
      no_lost_charge C hf hE S.zeroIndex (Complex.equivRealProdCLM z) hc
        (relativeContinuationDisk z) (fun r _ ↦ relativeContinuationDisk_measurable z r)
        (fun r _ ↦ relativeContinuationDisk_subset_relativeBall z r) ?_
    intro r hr
    simpa only [S.literal_zero,Prod.mk_zero_zero,add_zero] using C.central.level.2.2.1 z hz r hr
  · intro i
    exact Finset.eq_empty_iff_forall_notMem.2 fun z hz ↦
      no_lost_charge C hf hE i.val z ht (relativeBall z)
        (fun _ _ ↦ measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet)
        (fun _ _ ↦ Subset.rfl) ((C.level i).profile.concentration_mass z hz)

end JainFirst.Unconditional.FixedContinuationFiniteness
