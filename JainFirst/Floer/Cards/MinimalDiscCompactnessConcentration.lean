module

public import JainFirst.Floer.DiscAnalysis
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# No concentration once a disc limit carries the threshold area

Integrals on compact subsets away from the finite exceptional set recover the limit's
total area. A point with a uniform positive concentration cost would leave strictly
less than the threshold available on all of those compact subsets.
-/

public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace JainFirst.Floer

private theorem tendsto_integral_off_thickening (Z : Finset ℂ) {f : ℂ → ℝ}
    (hf : IntegrableOn f closedDisc) :
    Tendsto (fun n : ℕ ↦ ∫ z in closedDisc \ thickening (1 / ((n : ℝ) + 1)) (↑Z : Set ℂ), f z)
      atTop (𝓝 (∫ z in closedDisc, f z)) := by
  let K (n : ℕ) := closedDisc \ thickening (1 / ((n : ℝ) + 1)) (↑Z : Set ℂ)
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_closedBall _ _).diff isOpen_thickening
  have hmono : Monotone K := by
    intro n m hnm
    exact sdiff_subset_sdiff_right (thickening_mono (by gcongr) _)
  have hUnion : ⋃ n, K n = closedDisc \ (↑Z : Set ℂ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hx⟩ := mem_iUnion.1 hx
      exact ⟨hx.1, fun h ↦ hx.2 (self_subset_thickening (by positivity) _ h)⟩
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
        (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hx.2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine mem_iUnion.2 ⟨n, hx.1, fun h ↦ ?_⟩
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 h
      exact hball (mem_ball.2 (dist_comm z x ▸ hxz.trans hn)) hz
  have heq : (∫ z in ⋃ n, K n, f z) = ∫ z in closedDisc, f z := by
    rw [hUnion]
    apply setIntegral_congr_set
    have hZ : ∀ᵐ z ∂volume, z ∉ (↑Z : Set ℂ) := ae_iff.2 (by
      simpa only [not_not, ofPred_mem_eq] using Z.finite_toSet.countable.measure_zero volume)
    exact hZ.mono fun _ hz ↦ and_iff_left hz
  rw [← heq]
  exact tendsto_setIntegral_of_monotone (fun n ↦ (hK n).measurableSet) hmono
    (hf.mono_set (by rw [hUnion]; exact sdiff_subset))

/-- A limit density that already has at least the total sequence area leaves no room for
concentration. It is enough that integrals converge on compact subsets off a finite set,
with a positive cost in every relative ball about each exceptional point. -/
theorem area_eq_and_no_concentration_of_threshold {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (Z : Finset ℂ) {A δ : ℝ} (hδ : 0 < δ) (he : ∀ n, IntegrableOn (e n) closedDisc)
    (hg : IntegrableOn g closedDisc) (hnonneg : ∀ n z, z ∈ closedDisc → 0 ≤ e n z)
    (hA : ∀ n, ∫ z in closedDisc, e n z = A) (hmin : A ≤ ∫ z in closedDisc, g z)
    (hlim : ∀ K, IsCompact K → K ⊆ closedDisc \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z)))
    (hcost : ∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ w in ball z r ∩ closedDisc, e n w) :
    (∫ z in closedDisc, g z) = A ∧ Z = ∅ := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let K (k : ℕ) := closedDisc \ thickening (r k) (↑Z : Set ℂ)
  have hK (k : ℕ) : IsCompact (K k) := (isCompact_closedBall _ _).diff isOpen_thickening
  have hKZ (k : ℕ) : K k ⊆ closedDisc \ (↑Z : Set ℂ) :=
    sdiff_subset_sdiff_right (self_subset_thickening (by dsimp [r]; positivity) _)
  have hKlim := tendsto_integral_off_thickening Z hg
  have hupper (k : ℕ) : (∫ z in K k, g z) ≤ A := by
    apply le_of_tendsto (hlim (K k) (hK k) (hKZ k))
    exact Eventually.of_forall fun n ↦ (setIntegral_mono_set (he n)
      (ae_restrict_of_forall_mem measurableSet_closedBall (hnonneg n))
      (Eventually.of_forall (show K k ⊆ closedDisc from sdiff_subset))).trans_eq (hA n)
  refine ⟨le_antisymm (le_of_tendsto hKlim (Eventually.of_forall hupper)) hmin, ?_⟩
  by_contra hZ
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hZ
  have hcost' (k : ℕ) : (∫ w in K k, g w) ≤ A - δ := by
    let B := ball z (r k) ∩ closedDisc
    have hB : MeasurableSet B := measurableSet_ball.inter measurableSet_closedBall
    have hdisj : Disjoint (K k) B := disjoint_left.2 fun w hw hw' ↦ hw.2
      (mem_thickening_iff.2 ⟨z, hz, mem_ball.1 hw'.1⟩)
    apply le_of_tendsto (hlim (K k) (hK k) (hKZ k))
    filter_upwards [hcost z hz (r k) (by dsimp [r]; positivity)] with n hn
    have hsub : K k ∪ B ⊆ closedDisc := union_subset sdiff_subset inter_subset_right
    have hbound := (setIntegral_mono_set (he n)
      (ae_restrict_of_forall_mem measurableSet_closedBall (hnonneg n))
      (Eventually.of_forall hsub)).trans_eq (hA n)
    rw [setIntegral_union hdisj hB ((he n).mono_set sdiff_subset)
      ((he n).mono_set inter_subset_right)] at hbound
    linarith
  have hle : (∫ z in closedDisc, g z) ≤ A - δ :=
    le_of_tendsto hKlim (Eventually.of_forall hcost')
  linarith

end JainFirst.Floer
