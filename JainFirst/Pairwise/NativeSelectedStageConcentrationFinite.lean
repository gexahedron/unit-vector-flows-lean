module

public import JainFirst.Pairwise.NativeSelectedStageConcentrationInterior
public import JainFirst.StableExtraction2Accounting
import TauCeti.Topology.MetricSpace.SeparatedBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Joint physical budgets for graph-stage concentration

Disjoint neighborhoods of the actual source concentration points pay the
boundary or sphere cost. The same calculation simultaneously retains the
limiting mass on any compact set disjoint from these points. Every source
region in the argument is constructed from the points and the compact set.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeStageConcentration

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {s : Finset E} {datum : StripData (sphereProductForm (Dart E))}
  {input output : HamiltonianChord datum G.vertexConstraint (edgeStage s)}

include φ

/-- The actual density on a compact set away from finitely many concentration
points and all their sharp local costs share the same source energy bound. -/
theorem concentration_compact_mass_add_sum_cost_le_local_bound
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ complexStrip)
    (hcon : ∀ z ∈ Z, Concentrates u z)
    {K : Set ℂ} (hK : IsCompact K) (hKZ : Disjoint K (Z : Set ℂ))
    {U : Set ℂ} (hU : MeasurableSet U) (hKU : K ⊆ U)
    (hZU : ∀ z ∈ Z, U ∈ 𝓝 z) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ z in U, (u n).complexDensity z ≤ C)
    {b : ℝ} (hlim : Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z)
      atTop (𝓝 b)) :
    b + ∑ z ∈ Z, cost z ≤ C := by
  classical
  obtain ⟨r, hr, hball, hsep⟩ :=
    exists_pos_closedBall_subset_and_lt_dist (T := Z) (U := fun _ ↦ U ∩ Kᶜ)
      (fun z hz ↦ inter_mem (hZU z hz) (hK.isClosed.isOpen_compl.mem_nhds
        (fun hzk ↦ Set.disjoint_left.1 hKZ hzk hz)))
  let S : Option Z → Set ℂ
    | none => K
    | some z => ball z.val r ∩ complexStrip
  have hS (i) : MeasurableSet (S i) := by
    cases i with
    | none => exact hK.measurableSet
    | some z => exact measurableSet_ball.inter isClosed_complexStrip.measurableSet
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some z =>
        exact Set.disjoint_left.2 fun w hw hwb ↦
          (hball z.val z.property (ball_subset_closedBall hwb.1)).2 hw
    | some z =>
      cases j with
      | none =>
        exact Set.disjoint_left.2 fun w hwb hw ↦
          (hball z.val z.property (ball_subset_closedBall hwb.1)).2 hw
      | some z' =>
        apply (ball_disjoint_ball (by
          have hne : z.val ≠ z'.val := fun he ↦ hij (congrArg some (Subtype.ext he))
          linarith [hsep z.val z.property z'.val z'.property hne])).mono
          inter_subset_left inter_subset_left
  have hSU (i) : S i ⊆ U := by
    cases i with
    | none => exact hKU
    | some z => exact fun _ hw ↦ (hball z.val z.property (ball_subset_closedBall hw.1)).1
  have hbudget (n : ℕ) :
      (∫ z in K, (u n).complexDensity z) +
        ∑ z ∈ Z, ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w ≤
          ∫ z in U, (u n).complexDensity z := by
    have hb := StableExtraction.sum_setIntegral_le_total_of_disjoint
      (D := U) (S := S) hU (u n).integrable_complexDensity.integrableOn
      (fun z _ ↦ (u n).complexDensity_nonneg z) hS hSU hdisj
    simp only [Fintype.sum_option, S] at hb
    have hsum : (∑ z : Z, ∫ w in ball (z : ℂ) r ∩ complexStrip,
        (u n).complexDensity w) =
        ∑ z ∈ Z, ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w :=
      Finset.sum_coe_sort Z (fun z ↦ ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w)
    rw [hsum] at hb
    exact hb
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      b + ∑ z ∈ Z, (cost z - δ) ≤ C := by
    apply le_of_tendsto (hlim.add_const _)
    have hevent : ∀ᶠ n in atTop, ∀ z ∈ Z,
        cost z - δ <
          ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w :=
      (eventually_all_finset Z).2 fun z hz ↦
        concentration_eventually_local_mass φ u hA (hZ hz) (hcon z hz) hr
          (sub_lt_self _ hδ)
    filter_upwards [hevent, hC] with n hn hCn
    exact (add_le_add le_rfl (Finset.sum_le_sum fun z hz ↦ (hn z hz).le)).trans
      ((hbudget n).trans hCn)
  have hlimCost : Tendsto (fun k : ℕ ↦ b +
      ∑ z ∈ Z, (cost z - 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (b + ∑ z ∈ Z, cost z)) := by
    simpa only [sub_zero] using tendsto_const_nhds.add
      (tendsto_finsetSum Z fun _ _ ↦
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact le_of_tendsto hlimCost (Eventually.of_forall fun k ↦ happrox _ (by positivity))

/-- The actual density on a compact set away from the concentration points
and all their sharp local costs share the total source energy bound. -/
theorem concentration_compact_mass_add_sum_cost_le
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ complexStrip)
    (hcon : ∀ z ∈ Z, Concentrates u z)
    {K : Set ℂ} (hK : IsCompact K) (hKZ : Disjoint K (Z : Set ℂ))
    {b : ℝ} (hlim : Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z)
      atTop (𝓝 b)) :
    b + ∑ z ∈ Z, cost z ≤ A :=
  concentration_compact_mass_add_sum_cost_le_local_bound φ u hA Z hZ hcon hK hKZ
    MeasurableSet.univ (subset_univ _) (fun _ _ ↦ univ_mem)
    (Eventually.of_forall fun n ↦ by
      simpa only [setIntegral_univ, (u n).integral_complexDensity] using hA n) hlim

/-- Finitely many actual concentration points pay their boundary and interior
costs from the original energy bound, without a bubble-tree hypothesis. -/
theorem concentration_sum_cost_le
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ complexStrip)
    (hcon : ∀ z ∈ Z, Concentrates u z) :
    ∑ z ∈ Z, cost z ≤ A := by
  have h := concentration_compact_mass_add_sum_cost_le φ u hA Z hZ hcon
    isCompact_empty (Set.empty_disjoint _)
    (show Tendsto (fun n ↦ ∫ z in (∅ : Set ℂ), (u n).complexDensity z)
      atTop (𝓝 0) by simpa only [setIntegral_empty] using tendsto_const_nhds)
  simpa only [zero_add] using h

/-- The uniform disc cost gives the sharp coarse cardinality bound. -/
theorem concentration_card_two_pi_le
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ complexStrip)
    (hcon : ∀ z ∈ Z, Concentrates u z) :
    (Z.card : ℝ) * (2 * Real.pi) ≤ A :=
  StableExtraction.card_mul_gap_le_area Z
    (fun z _ ↦ two_pi_le_cost z)
    (concentration_sum_cost_le φ u hA Z hZ hcon)

end JainFirst.Pairwise.NativeStageConcentration
