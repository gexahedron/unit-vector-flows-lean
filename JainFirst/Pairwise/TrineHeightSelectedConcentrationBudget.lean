module

public import JainFirst.Pairwise.TrineConcentrationBudgetFinite
public import JainFirst.NativeStripProfileCore
import all JainFirst.NativeStripSeparatedWindows
import all JainFirst.NativeStripShiftMass
import all JainFirst.StripNativeConcentration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The joint energy and concentration budget of selected trine profiles

Each actual selected profile pays both its complete strip energy and the
sharp cost of every retained concentration point. A fixed translated source
window eventually carries any amount strictly below this combined cost.
Separated profiles therefore share one finite budget from the original
sequence. No recursive bubble tree or energy conservation is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- The selected source-footprint concentration is precisely concentration
of the actual longitudinally shifted sequence. -/
theorem trineSelectedStripProfile_concentration
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : TrineSelectedStripProfile u c χ) {z : ℂ} (hz : z ∈ p.concentration) :
    TrineStripConcentration (fun n ↦ (u n).longitudinalShift (c n)) z := by
  refine ⟨χ, hχ, fun r hr ↦ ?_⟩
  filter_upwards [p.concentration_mass z hz r hr] with n hn
  rw [(u n).longitudinalShift_mass (c n)
    (measurableSet_ball.inter isClosed_complexStrip.measurableSet)]
  exact hn

/-- A fixed actual source window eventually carries every amount strictly
below the complete profile energy plus all its sharp concentration costs. -/
theorem trineSelectedStripProfile_eventually_lt_windowMass
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : TrineSelectedStripProfile u c χ) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {C : ℝ} (hC : C < p.strip.energy +
      ∑ z ∈ p.concentration, trineConcentrationCost z) :
    ∃ R > (0 : ℝ), ∀ᶠ n in atTop, C < (u n).longitudinalWindowMass (c n) R := by
  classical
  let K (k : ℕ) := stripProfileCore p.concentration ((k : ℝ) + 1) (1 / ((k : ℝ) + 1))
  have hK (k : ℕ) : IsCompact (K k) := isCompact_stripProfileCore _ _ _
  have hKP (k : ℕ) : K k ⊆ complexStrip \ (p.concentration : Set ℂ) :=
    stripProfileCore_subset_punctured (by positivity)
  have ht := (tendsto_stripProfileCore_energy p.strip p.concentration
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).add_const
      (∑ z ∈ p.concentration, trineConcentrationCost z)
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds hC)).exists
  obtain ⟨R, hR, hcontain⟩ :=
    ((hK k).union p.concentration.finite_toSet.isCompact).isBounded.subset_ball_lt 0 (0 : ℂ)
  refine ⟨R, hR, ?_⟩
  by_contra hb
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  let w (n : ℕ) := (u (σ n)).longitudinalShift (c (σ n))
  have hw (n : ℕ) : (w n).energy ≤ A :=
    ((u (σ n)).longitudinalShift_energy (c (σ n))).trans_le (hA (σ n))
  have hcon (z : ℂ) (hz : z ∈ p.concentration) : TrineStripConcentration w z :=
    (trineSelectedStripProfile_concentration hχ p hz).subsequence hσ.tendsto_atTop
  have hmass : ∀ᶠ n in atTop,
      ∫ z in closedBall (0 : ℂ) R, (w n).complexDensity z ≤ C := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [native_mass_inter_strip _ measurableSet_closedBall, inter_comm]
    rw [(u (σ n)).longitudinalShift_mass (c (σ n))
      (isClosed_complexStrip.measurableSet.inter measurableSet_closedBall)]
    exact le_of_not_gt (hbad n)
  have hlocal : Tendsto (fun n ↦ ∫ z in K k, (w n).complexDensity z) atTop
      (𝓝 (∫ z in K k, p.strip.complexDensity z)) := by
    convert (p.compact_mass (K k) (hK k) (hKP k)).comp hσ.tendsto_atTop using 1
    ext n
    exact (u (σ n)).longitudinalShift_mass (c (σ n)) (hK k).measurableSet
  have hcost := trine_concentration_compact_mass_add_sum_cost_le_local_bound w hw
    p.concentration p.concentration_subset hcon (hK k)
    (Set.disjoint_left.2 fun z hz hzp ↦ (hKP k hz).2 hzp)
    measurableSet_closedBall
    (fun z hz ↦ ball_subset_closedBall (hcontain (Or.inl hz)))
    (fun z hz ↦ mem_of_superset (isOpen_ball.mem_nhds (hcontain (Or.inr hz)))
      ball_subset_closedBall) hmass hlocal
  exact (not_lt_of_ge hcost) hk

/-- One complete retained profile and its actual concentration points share
the original source energy bound. -/
theorem trineSelectedStripProfile_energy_add_sum_cost_le
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : TrineSelectedStripProfile u c χ) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    p.strip.energy + ∑ z ∈ p.concentration, trineConcentrationCost z ≤ A := by
  by_contra hb
  obtain ⟨R, _, hR⟩ := trineSelectedStripProfile_eventually_lt_windowMass hχ p hA
    (lt_of_not_ge hb)
  obtain ⟨n, hn⟩ := hR.exists
  have hle := setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u n).complexDensity_nonneg)
    (Eventually.of_forall (subset_univ (longitudinalWindow (c n) R)))
  have hm : (u n).longitudinalWindowMass (c n) R ≤ (u n).energy := by
    simpa only [Strip.longitudinalWindowMass, setIntegral_univ, (u n).integral_complexDensity] using hle
  exact hn.not_ge (hm.trans (hA n))

/-- The complete energies of an arbitrary finite separated family and all
its boundary and interior concentration costs satisfy one original budget. -/
theorem trineSelectedStripProfiles_sum_energy_add_sum_cost_le
    {ι : Type*} [Fintype ι] {u : ℕ → Strip D input output}
    {c : ι → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, TrineSelectedStripProfile u (c i) χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) :
    (∑ i, ((p i).strip.energy +
      ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ A := by
  classical
  let cost (i : ι) := (p i).strip.energy +
    ∑ z ∈ (p i).concentration, trineConcentrationCost z
  have happrox (δ : ℝ) (hδ : 0 < δ) : ∑ i, (cost i - δ) ≤ A := by
    have hwin (i : ι) : ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
        cost i - δ < (u n).longitudinalWindowMass (c i n) R :=
      trineSelectedStripProfile_eventually_lt_windowMass hχ (p i) hA (sub_lt_self _ hδ)
    choose R _ hmass using hwin
    have hdisj : ∀ᶠ n in atTop,
        Pairwise (Disjoint on fun i ↦ longitudinalWindow (c i n) (R i)) := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ (h hij).elim
      exact ((hSep i j hij).eventually (eventually_gt_atTop (R i + R j))).mono
        fun _ h _ ↦ longitudinalWindow_disjoint h
    obtain ⟨n, hn, hd⟩ := ((eventually_all.2 hmass).and hdisj).exists
    have hs := StableExtraction.sum_setIntegral_le_total_of_disjoint
      (D := univ) MeasurableSet.univ (u n).integrable_complexDensity.integrableOn
      (fun z _ ↦ (u n).complexDensity_nonneg z)
      (fun i ↦ longitudinalWindow_measurable (c i n) (R i)) (fun _ ↦ subset_univ _) hd
    calc
      (∑ i, (cost i - δ)) ≤ ∑ i, (u n).longitudinalWindowMass (c i n) (R i) :=
        Finset.sum_le_sum fun i _ ↦ (hn i).le
      _ ≤ (u n).energy := by
        simpa only [Strip.longitudinalWindowMass, setIntegral_univ, (u n).integral_complexDensity] using hs
      _ ≤ A := hA n
  have ht : Tendsto (fun k : ℕ ↦ ∑ i, (cost i - 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (∑ i, cost i)) := by
    simpa only [sub_zero] using tendsto_finsetSum Finset.univ fun _ _ ↦
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto ht (Eventually.of_forall fun k ↦ happrox _ (by positivity))

end JainFirst.Pairwise.TrineAmbient
