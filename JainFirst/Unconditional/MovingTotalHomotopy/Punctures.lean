module
public import JainFirst.Unconditional.MovingTotalHomotopy.Charge

public import JainFirst.Unconditional.MovingEndInverse.Vanishing
import all JainFirst.StripCompactnessRescaling

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Smooth extraction may initially omit a finite set on each component. The energy equality makes every one of these sets empty. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

open JainFirst.Unconditional.FixedContinuationFiniteness
variable {i o : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2} {X : Layer form}

local notation "saw" => Seen (x := fun _ ↦ i) (y := fun _ ↦ o)
local notation "paid" => Pays (high := fun _ _ ↦ U) (x := fun _ ↦ i) (y := fun _ ↦ o)


def punctured (z : R2) (m : ℕ) :=
  continuationEnergyRectangle m \ relativeBall z (1 / ((m:ℝ)+1))

theorem punctured_measurable (z : R2) (m : ℕ) : MeasurableSet (punctured z m) :=
  (continuationEnergyRectangle_measurable m).diff
    (measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet)

theorem punctured_subset (z : R2) (m : ℕ) : punctured z m ⊆ closedStrip :=
  fun _ h ↦ continuationEnergyRectangle_subset_closedStrip m h.1

theorem punctured_limit (z : R2) {e : R2 → ℝ} (he : IntegrableOn e closedStrip) :
    Tendsto (fun m ↦ ∫ q in punctured z m, e q) atTop (𝓝 (∫ q in closedStrip, e q)) := by
  let f := fun m ↦ (punctured z m).indicator e
  have ht : Tendsto (fun m ↦ ∫ q in closedStrip, f m q) atTop
      (𝓝 (∫ q in closedStrip, e q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖e q‖)
      (Eventually.of_forall fun m ↦ (Integrable.indicator he (punctured_measurable z m)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      (Integrable.norm he)
    have hz : ∀ᵐ q : R2 ∂volume, q ∉ ({z} : Set R2) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
    apply (ae_restrict_iff' (isClosed_Icc.preimage continuous_snd).measurableSet).2
    filter_upwards [hz] with q hq hS
    have hne : q ≠ z := hq
    obtain ⟨N,hN⟩ := mem_iUnion.1 (show q ∈ ⋃ n, continuationEnergyRectangle n by
      rwa [continuationEnergyRectangle_exhausts])
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (dist_pos.mpr hne))] with m hm hr
    exact (indicator_of_mem (s := punctured z m) (a := q)
      ⟨continuationEnergyRectangle_mono hm hN,fun h ↦ hr.not_ge (mem_ball.mp h.1).le⟩ e).symm
  apply ht.congr'
  filter_upwards with m
  rw [show f m = (punctured z m).indicator e from rfl,integral_indicator (punctured_measurable z m),
    Measure.restrict_restrict (punctured_measurable z m),inter_eq_left.mpr (punctured_subset z m)]

theorem unpunctured {ι : Type} [Fintype ι]
    (c : ι → ℕ → ℝ)
    (hsep : ∀ j k, j ≠ k → Tendsto (fun n ↦ |c j n - c k n|) atTop atTop)
    (Y : ι → Layer form) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j, Recorded u δ σ (c j) (Y j))
    (hE : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ j, (Y j).strip.energy))) :
    ∀ j, (saw) u σ (c j) ∅ (Y j).strip := by
  classical
  choose F hf hp using h
  intro j
  suffices F j = ∅ by rw [← this]; exact hf j
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro z hz
  let e := fun k ↦ continuationDensity (Y k).data (Y k).strip.map
  let total := ∑ k, (Y k).strip.energy
  have hB := hE.eventually (gt_mem_nhds (show total < total + δ/2 by linarith))
  have hv : Tendsto (fun m ↦ ∑ k, ∫ q in punctured z m, e k q) atTop (𝓝 total) := by
    have hh := tendsto_finsetSum (Finset.univ : Finset ι) fun k _ ↦
      punctured_limit z (continuationDensity_integrable_closed (Y k).strip)
    simpa only [e,total,continuation_integral_closed_eq_energy] using hh
  have hh : total ≤ total + δ/2 - δ := by
    apply le_of_tendsto hv
    filter_upwards with m
    let r := 1 / ((m:ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    have hw : ∀ q ∈ punctured z m ∪ relativeBall z r, |q.1| ≤ max ((m:ℝ)+1) (|z.1| + r) := by
      rintro q (hq|hq)
      · exact le_max_of_le_left (abs_le.mpr hq.1.1)
      apply le_max_of_le_right
      have hh := (le_max_left (dist q.1 z.1) (dist q.2 z.2)).trans (mem_ball.mp hq.1).le
      rw [Real.dist_eq] at hh
      have h' := abs_add_le (q.1-z.1) z.1
      rw [sub_add_cancel] at h'
      linarith
    refine charged_window_sum (D := D ∘ σ) (lower := low ∘ σ) (upper := fun _ _ ↦ U)
      (input := fun _ ↦ i) (output := fun _ ↦ o) (fun n ↦ u (σ n)) c hsep
      (punctured_measurable z m)
      (measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet)
      (punctured_subset z m) (fun _ h ↦ h.2) disjoint_sdiff_left hw
      (e := e) ?_ (hB.mono fun _ hb ↦ hb.le) j (hp j z hz r hr)
    intro k
    have hF : ∀ᵐ q : R2 ∂volume, q ∉ (F k : Set R2) :=
      measure_eq_zero_iff_ae_notMem.1 ((F k).finite_toSet.measure_zero volume)
    apply (ae_restrict_iff' (punctured_measurable z m)).2
    filter_upwards [hF,closedStrip_ae_le_openStrip (punctured_subset z m)] with q hq ho hw
    exact (hf k).2 q ⟨ho hw,hq⟩
  linarith

end JainFirst.Unconditional.MovingEndInverse
