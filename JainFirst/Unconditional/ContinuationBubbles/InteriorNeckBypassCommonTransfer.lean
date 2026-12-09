module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommon
import all JainFirst.StripCompactnessRescaling

/-! A single genuine outer physical source ball supplies each clean
compact lens window. Actual paid native bounds pass to a further
original selection without assuming a new paid exhaustion. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

/-- All compact lens points are physically in the one genuine outer
source ball once the actual scale ratio vanishes. The centre is the
original drifting physical centre. -/
theorem interior_neck_lens_compact_eventually_in_outer_ball
    {c : ℕ → ℂ} {d ρ : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hRatio : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0)) {μ : ℝ} (hμ : 0 < μ)
    {T : Set ℂ} (hT : IsCompact T) :
    ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T (ball (c n) (μ*ρ n)) := by
  obtain ⟨R,hR⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  let C := max R 1
  have hBound : Tendsto (fun n ↦ (d n/ρ n)*C) atTop (𝓝 0) :=
    by simpa only [zero_mul] using hRatio.mul_const C
  filter_upwards [hBound.eventually (Iio_mem_nhds hμ)] with n hn x hx
  change dist (aff (c n) (d n) x) (c n) < μ*ρ n
  rw [dist_eq_norm]
  change ‖c n+d n • x-c n‖ < μ*ρ n
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)]
  have hX : ‖x‖ ≤ C := (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left _ _)
  change (d n/ρ n)*C < μ at hn
  rw [show (d n/ρ n)*C = (d n*C)/ρ n by ring] at hn
  exact (mul_le_mul_of_nonneg_left hX (hd n).le).trans_lt ((div_lt_iff₀ (hρ n)).1 hn)

/-- The compact exhaustion is simultaneous in the original sequence.
Each lens may use a different original center so long as that entire
outer ball is actually in the local source domain (no fake extension). -/
theorem simultaneous_interior_neck_lens_exhaustion_of_outer_balls
    {ι X : Type*} (f : ℂ → X) {V : ℕ → Set X}
    {c : ι → ℕ → ℂ} {d : ι → ℕ → ℝ} {ρ : ℕ → ℝ}
    (hd : ∀ i n, 0 < d i n) (hρ : ∀ n, 0 < ρ n)
    (hRatio : ∀ i, Tendsto (fun n ↦ d i n/ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ i, ∀ᶠ n in atTop, MapsTo f (ball (c i n) (μ*ρ n)) (V n)) :
    ∀ i T, IsCompact T → ∀ᶠ n in atTop, MapsTo (f ∘ aff (c i n) (d i n)) T (V n) := by
  intro i T hT
  filter_upwards [hPhysical i,
    interior_neck_lens_compact_eventually_in_outer_ball (hd i) hρ (hRatio i) hμ hT] with n hn hA
  exact hn.comp hA

/-- The paid-core bound is eventually uniform over every admissible
original test set, not just a fixed family identified before refinement. -/
theorem NativeInteriorNeckPaidCoreControl.eventually_uniform
    {g : ℕ → ℂ → ℝ} {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core) {θ : ℝ} (hθ : 0 < θ) :
    ∃ m : ℕ, ∀ᶠ n in atTop, ∀ T : Set ℂ, T ⊆ allowed n → Disjoint T (core m n) →
      (∫ z in T,g n z) < θ := by
  classical
  obtain ⟨m,hm⟩ := hPaid θ hθ
  let Bad (n : ℕ) (T : Set ℂ) : Prop :=
    T ⊆ allowed n ∧ Disjoint T (core m n) ∧ ¬ (∫ z in T,g n z) < θ
  have hChoose (n : ℕ) : ∃ T : Set ℂ, T ⊆ allowed n ∧ Disjoint T (core m n) ∧
      ((∃ S, Bad n S) → ¬ (∫ z in T,g n z) < θ) := by
    by_cases h : ∃ S, Bad n S
    · obtain ⟨S,hS,hD,hMass⟩ := h
      exact ⟨S,hS,hD,fun _ ↦ hMass⟩
    · exact ⟨∅,empty_subset _,by simp,fun h' ↦ (h h').elim⟩
  choose T hT hD hBad using hChoose
  refine ⟨m,?_⟩
  filter_upwards [hm (Eventually.of_forall hT) (Eventually.of_forall hD)] with n hn S hS hSdisj
  by_contra hSbad
  exact (hBad n ⟨S,hS,hSdisj,hSbad⟩) hn

/-- Refine the one actual original selection, retaining paid-core control
also for new source tests formed by that further ghost selection. -/
theorem NativeInteriorNeckPaidCoreControl.refine
    {g : ℕ → ℂ → ℝ} {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeInteriorNeckPaidCoreControl (g ∘ τ) (allowed ∘ τ) (fun m ↦ core m ∘ τ) := by
  intro θ hθ
  obtain ⟨m,hm⟩ := hPaid.eventually_uniform hθ
  refine ⟨m,?_⟩
  intro T hAllowed hAvoid
  filter_upwards [hτ.tendsto_atTop.eventually hm,hAllowed,hAvoid] with n hM hA hD
  exact hM (T n) hA hD

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_neck_lens_compact_eventually_in_outer_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_neck_lens_compact_eventually_in_outer_ball

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.simultaneous_interior_neck_lens_exhaustion_of_outer_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.simultaneous_interior_neck_lens_exhaustion_of_outer_balls

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.eventually_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.eventually_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.refine
