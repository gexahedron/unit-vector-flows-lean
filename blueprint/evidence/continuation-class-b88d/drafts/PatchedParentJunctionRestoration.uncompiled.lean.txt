module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalWholeMarkConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parent convergence through matched shrinking caps

Original junction theorems control every strict sequence of probes outside
the child cuts. A diagonal contradiction turns that sequential statement
into uniform neighbourhood control on the original exterior. On the cuts,
the complement is close to the matching parent value at each attachment;
the cuts themselves shrink to those attachments. These two controls restore
whole-domain parent convergence using the existing puncture-restoration
theorem. The complementary maps need not solve any differential equation.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Control of all strict exterior probes gives one fixed neighbourhood
for each target neighbourhood. The exterior predicate may vary with the
sequence index and need not be open or closed. -/
theorem original_junction_probes_give_exterior_neighbourhood_control
    {X M : Type*} [MetricSpace X] [TopologicalSpace M]
    {S : Set X} {q : X} {y : M}
    (u : ℕ → X → M) (exterior : ℕ → X → Prop)
    (hProbe : ∀ (τ : ℕ → ℕ), StrictMono τ →
      ∀ (z : ℕ → X), (∀ n, z n ∈ S) → Tendsto z atTop (𝓝 q) →
        (∀ n, exterior (τ n) (z n)) →
        Tendsto (fun n ↦ u (τ n) (z n)) atTop (𝓝 y)) :
    ∀ U ∈ 𝓝 y, ∃ r > 0, ∀ᶠ n in atTop,
      ∀ x ∈ S, dist x q < r → exterior n x → u n x ∈ U := by
  classical
  intro U hU
  by_contra hNo
  have hBad (k N : ℕ) :
      ∃ n ≥ N, ∃ x ∈ S, dist x q < 1 / ((k : ℝ) + 1) ∧
        exterior n x ∧ u n x ∉ U := by
    by_contra hBad
    apply hNo
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro n hn x hx hdist hext
    by_contra hnot
    exact hBad ⟨n, hn, x, hx, hdist, hext, hnot⟩
  choose next hnext point hpointS hpointDist hpointExt hpointNot using hBad
  let bound : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun j b ↦ next j b + 1) k
  let τ : ℕ → ℕ := fun k ↦ next k (bound k)
  let z : ℕ → X := fun k ↦ point k (bound k)
  have hτ : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro k
    calc
      τ k < τ k + 1 := Nat.lt_succ_self _
      _ = bound (k + 1) := rfl
      _ ≤ τ (k + 1) := hnext (k + 1) (bound (k + 1))
  have hz : Tendsto z atTop (𝓝 q) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hsmall.eventually (Iio_mem_nhds hε)] with k hk
    exact (hpointDist k (bound k)).trans hk
  have hValue := hProbe τ hτ z (fun k ↦ hpointS k (bound k)) hz
    (fun k ↦ hpointExt k (bound k))
  obtain ⟨k, hk⟩ := (hValue.eventually hU).exists
  exact hpointNot k (bound k) hk

/-- A finite family of shrinking cuts with matching cap values is
uniformly close to the parent value near any parent point. This uses
only continuity of the parent and the stated geometric shrinking. -/
theorem matched_shrinking_caps_give_neighbourhood_control
    {X M J : Type*} [MetricSpace X] [MetricSpace M] [Finite J]
    {S : Set X} {f : X → M}
    (hf : ContinuousOn f S)
    (site : J → X) (hSite : ∀ j, site j ∈ S)
    (cut : J → ℕ → Set X)
    (hShrink : ∀ j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ x ∈ cut j n, dist x (site j) < δ)
    (v : ℕ → X → M) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hCap : ∀ᶠ n in atTop, ∀ j x, x ∈ S → x ∈ cut j n →
      dist (v n x) (f (site j)) ≤ ε n)
    {q : X} (hq : q ∈ S) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ᶠ n in atTop,
      ∀ x ∈ S, dist x q < r → (∃ j, x ∈ cut j n) →
        dist (v n x) (f q) < η := by
  obtain ⟨δ, hδ, hParent⟩ :=
    Metric.continuousWithinAt_iff.1 (hf q hq) (η / 2) (half_pos hη)
  have hCuts : ∀ᶠ n in atTop, ∀ j, ∀ x ∈ cut j n,
      dist x (site j) < δ / 2 :=
    Filter.eventually_all.2 (fun j ↦ hShrink j (δ / 2) (half_pos hδ))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hCuts, hCap, hε.eventually (Iio_mem_nhds (half_pos hη))]
    with n hCn hCapn hError x hx hxq hCovered
  obtain ⟨j, hj⟩ := hCovered
  have hsiteq : dist (site j) q < δ := by
    have hCut := hCn j x hj
    have hTri := dist_triangle (site j) x q
    rw [dist_comm (site j) x] at hTri
    linarith
  have hParentValue := hParent (hSite j) hsiteq
  have hCapValue := hCapn j x hx hj
  have hTri := dist_triangle (v n x) (f (site j)) (f q)
  linarith

/-- Original exterior junction limits and matched shrinking cap images
restore locally uniform convergence across every closed set of parent
attachments. The same complement is used inside and outside the cuts;
only its exterior error must vanish. No equation or energy premise is
imposed on that complement. -/
theorem patched_parent_values_locally_uniform_of_original_junction_probes
    {X M J : Type*} [MetricSpace X] [MetricSpace M] [Finite J]
    {S F : Set X} (hF : IsClosed F) {f : X → M}
    (hf : ContinuousOn f S)
    (site : J → X) (hSite : ∀ j, site j ∈ S)
    (cut : J → ℕ → Set X)
    (hShrink : ∀ j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ x ∈ cut j n, dist x (site j) < δ)
    (u v : ℕ → X → M) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hCap : ∀ᶠ n in atTop, ∀ j x, x ∈ S → x ∈ cut j n →
      dist (v n x) (f (site j)) ≤ ε n)
    (hOutside : ∀ᶠ n in atTop, ∀ x ∈ S,
      (∀ j, x ∉ cut j n) → dist (v n x) (u n x) ≤ ε n)
    (hProbe : ∀ q ∈ S ∩ F, ∀ (τ : ℕ → ℕ), StrictMono τ →
      ∀ (z : ℕ → X), (∀ n, z n ∈ S) → Tendsto z atTop (𝓝 q) →
        (∀ n j, z n ∉ cut j (τ n)) →
        Tendsto (fun n ↦ u (τ n) (z n)) atTop (𝓝 (f q)))
    (hAway : TendstoLocallyUniformlyOn v f atTop (S \ F)) :
    TendstoLocallyUniformlyOn v f atTop S := by
  apply original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform
    hF hf hAway
  intro q hq U hU
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨rE, hrE, hExt⟩ :=
    original_junction_probes_give_exterior_neighbourhood_control
      u (fun n x ↦ ∀ j, x ∉ cut j n) (hProbe q hq)
      (ball (f q) (η / 2)) (ball_mem_nhds _ (half_pos hη))
  obtain ⟨rC, hrC, hInside⟩ :=
    matched_shrinking_caps_give_neighbourhood_control
      hf site hSite cut hShrink v ε hε hCap hq.1 hη
  refine ⟨ball q (min rE rC) ∩ S, ?_, ?_⟩
  · exact Metric.mem_nhdsWithin_iff.2 ⟨min rE rC, lt_min hrE hrC, Subset.rfl⟩
  · filter_upwards [hExt, hInside, hOutside,
      hε.eventually (Iio_mem_nhds (half_pos hη))]
      with n hEn hCn hOn hError x hx
    apply hηU
    apply mem_ball.2
    have hxq := mem_ball.1 hx.1
    by_cases hCovered : ∃ j, x ∈ cut j n
    · exact hCn x hx.2 (hxq.trans_le (min_le_right _ _)) hCovered
    · have hEx : ∀ j, x ∉ cut j n := fun j hj ↦ hCovered ⟨j, hj⟩
      have hOrig := mem_ball.1
        (hEn x hx.2 (hxq.trans_le (min_le_left _ _)) hEx)
      have hErrorValue := hOn x hx.2 hEx
      have hTri := dist_triangle (v n x) (u n x) (f q)
      linarith

/-- The same restoration argument needs exterior approximation only
on a fixed neighbourhood of each parent attachment. This local form
allows unrelated frontier cuts elsewhere in the original parent chart.
It retains the original strict-probe, cap-matching and away-convergence
premises, with no equation imposed on the complement. -/
theorem patched_parent_values_locally_uniform_of_local_original_junction_probes
    {X M J : Type*} [MetricSpace X] [MetricSpace M] [Finite J]
    {S F : Set X} (hF : IsClosed F) {f : X → M}
    (hf : ContinuousOn f S)
    (site : J → X) (hSite : ∀ j, site j ∈ S)
    (cut : J → ℕ → Set X)
    (hShrink : ∀ j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ x ∈ cut j n, dist x (site j) < δ)
    (u v : ℕ → X → M) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hCap : ∀ᶠ n in atTop, ∀ j x, x ∈ S → x ∈ cut j n →
      dist (v n x) (f (site j)) ≤ ε n)
    (hOutside : ∀ q ∈ S ∩ F, ∃ r > 0, ∀ᶠ n in atTop,
      ∀ x ∈ S, dist x q < r →
        (∀ j, x ∉ cut j n) → dist (v n x) (u n x) ≤ ε n)
    (hProbe : ∀ q ∈ S ∩ F, ∀ (τ : ℕ → ℕ), StrictMono τ →
      ∀ (z : ℕ → X), (∀ n, z n ∈ S) → Tendsto z atTop (𝓝 q) →
        (∀ n j, z n ∉ cut j (τ n)) →
        Tendsto (fun n ↦ u (τ n) (z n)) atTop (𝓝 (f q)))
    (hAway : TendstoLocallyUniformlyOn v f atTop (S \ F)) :
    TendstoLocallyUniformlyOn v f atTop S := by
  apply original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform
    hF hf hAway
  intro q hq U hU
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨rE, hrE, hExt⟩ :=
    original_junction_probes_give_exterior_neighbourhood_control
      u (fun n x ↦ ∀ j, x ∉ cut j n) (hProbe q hq)
      (ball (f q) (η / 2)) (ball_mem_nhds _ (half_pos hη))
  obtain ⟨rC, hrC, hInside⟩ :=
    matched_shrinking_caps_give_neighbourhood_control
      hf site hSite cut hShrink v ε hε hCap hq.1 hη
  obtain ⟨rO, hrO, hOutsideLocal⟩ := hOutside q hq
  refine ⟨ball q (min rE (min rC rO)) ∩ S, ?_, ?_⟩
  · exact Metric.mem_nhdsWithin_iff.2 ⟨min rE (min rC rO), lt_min hrE (lt_min hrC hrO), Subset.rfl⟩
  · filter_upwards [hExt, hInside, hOutsideLocal,
      hε.eventually (Iio_mem_nhds (half_pos hη))]
      with n hEn hCn hOn hError x hx
    apply hηU
    apply mem_ball.2
    have hxq := mem_ball.1 hx.1
    by_cases hCovered : ∃ j, x ∈ cut j n
    · exact hCn x hx.2 (hxq.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hCovered
    · have hEx : ∀ j, x ∉ cut j n := fun j hj ↦ hCovered ⟨j, hj⟩
      have hOrig := mem_ball.1
        (hEn x hx.2 (hxq.trans_le (min_le_left _ _)) hEx)
      have hErrorValue := hOn x hx.2
        (hxq.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hEx
      have hTri := dist_triangle (v n x) (u n x) (f q)
      linarith

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_junction_probes_give_exterior_neighbourhood_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_junction_probes_give_exterior_neighbourhood_control

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.matched_shrinking_caps_give_neighbourhood_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.matched_shrinking_caps_give_neighbourhood_control

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.patched_parent_values_locally_uniform_of_original_junction_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.patched_parent_values_locally_uniform_of_original_junction_probes

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.patched_parent_values_locally_uniform_of_local_original_junction_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.patched_parent_values_locally_uniform_of_local_original_junction_probes
