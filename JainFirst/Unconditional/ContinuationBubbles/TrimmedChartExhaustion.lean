module

public import JainFirst.StableExtractionArea

/-! Entire plane and closed half-plane area can be recovered on compact
pieces avoiding every already selected descendant attaching coordinate.
This justifies charging the whole bubble, not only its truncated mass. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- Growing radius and shrinking deleted neighborhoods, in the literal
parent affine chart. The outer domain is the actual plane or half-plane. -/
def trimmedBubbleDomain (S : Set ℂ) (Z : Finset ℂ) (n : ℕ) : Set ℂ :=
  (S ∩ closedBall 0 (n + 1)) \ thickening (1 / ((n : ℝ) + 1)) (Z : Set ℂ)

theorem trimmedBubbleDomain_isCompact {S : Set ℂ} (hS : IsClosed S) (Z : Finset ℂ) (n : ℕ) :
    IsCompact (trimmedBubbleDomain S Z n) := by
  exact ((isCompact_closedBall (0 : ℂ) ((n : ℝ)+1)).inter_left hS).diff isOpen_thickening

theorem trimmedBubbleDomain_mono (S : Set ℂ) (Z : Finset ℂ) :
    Monotone (trimmedBubbleDomain S Z) := by
  intro n m hnm
  have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hb : closedBall (0 : ℂ) ((n : ℝ)+1) ⊆ closedBall 0 (m+1) :=
    closedBall_subset_closedBall (by linarith)
  have ht : thickening (1 / ((m : ℝ)+1)) (Z : Set ℂ) ⊆ thickening (1 / ((n : ℝ)+1)) (Z : Set ℂ) :=
    thickening_mono (by gcongr) _
  intro z hz
  exact ⟨⟨hz.1.1,hb hz.1.2⟩,fun h ↦ hz.2 (ht h)⟩

theorem iUnion_trimmedBubbleDomain (S : Set ℂ) (Z : Finset ℂ) :
    (⋃ n, trimmedBubbleDomain S Z n) = S \ (Z : Set ℂ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact ⟨hn.1.1,fun hzZ ↦ hn.2 (self_subset_thickening (by positivity) _ hzZ)⟩
  · intro hz
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1
      (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨m,hm⟩ := exists_nat_gt ‖z‖
    let j := max n m
    have hnj : (n : ℝ) ≤ j := by exact_mod_cast le_max_left n m
    have hmj : (m : ℝ) ≤ j := by exact_mod_cast le_max_right n m
    refine mem_iUnion.2 ⟨j,⟨hz.1,?_⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      linarith
    · intro hthin
      obtain ⟨w,hw,hd⟩ := mem_thickening_iff.1 hthin
      have hrad : 1 / ((j : ℝ)+1) ≤ 1 / ((n : ℝ)+1) := by gcongr
      exact hball (mem_ball.2 (dist_comm w z ▸ (hd.trans_le hrad).trans hn)) hw

/-- This convergence pays each whole original bubble area: deleting finitely
many attaching coordinates does not change a Lebesgue integral. -/
theorem tendsto_integral_trimmedBubbleDomain {S : Set ℂ} (hS : IsClosed S)
    (Z : Finset ℂ) {f : ℂ → ℝ} (hf : IntegrableOn f S) :
    Tendsto (fun n ↦ ∫ z in trimmedBubbleDomain S Z n, f z)
      atTop (𝓝 (∫ z in S, f z)) := by
  have heq : (∫ z in ⋃ n, trimmedBubbleDomain S Z n, f z) = ∫ z in S, f z := by
    rw [iUnion_trimmedBubbleDomain]
    apply setIntegral_congr_set
    have hZ : ∀ᵐ z ∂volume, z ∉ (Z : Set ℂ) := ae_iff.2 (by
      simpa only [not_not, ofPred_mem_eq] using Z.finite_toSet.countable.measure_zero volume)
    exact hZ.mono fun _ hz ↦ and_iff_left hz
  rw [← heq]
  exact tendsto_setIntegral_of_monotone (fun n ↦ (trimmedBubbleDomain_isCompact hS Z n).measurableSet)
    (trimmedBubbleDomain_mono S Z) (hf.mono_set (by rw [iUnion_trimmedBubbleDomain]; exact sdiff_subset))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.trimmedBubbleDomain_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.trimmedBubbleDomain_isCompact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.trimmedBubbleDomain_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.trimmedBubbleDomain_mono

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.iUnion_trimmedBubbleDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.iUnion_trimmedBubbleDomain

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_integral_trimmedBubbleDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_integral_trimmedBubbleDomain
