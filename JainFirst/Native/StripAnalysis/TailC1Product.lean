module

public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.BlockF2TraceBound
import Mathlib.Order.Filter.Finite

/-!
# A common first-jet rate for a finite product of strip readouts

The product has the original maximum norm on the finite collection of
readouts. Each component retains its actual first derivative.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finitely many readouts at one end preserve the common C¹ rate in the
actual first derivative of their product. -/
theorem exists_closedStrip_tail_C1_pi {ι : Type} [Fintype ι]
    (f : Point → ι → V) (a : ι → V)
    {ℓ : Filter ℝ} {ρ : ℝ → ℝ} (hρ : ∀ᶠ s in ℓ, 0 ≤ ρ s)
    (hComp : ∀ i, ∃ C > (0 : ℝ), ∀ᶠ s in ℓ, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ f z i) S (s, t) ∧
      ‖f (s, t) i - a i‖ + ‖fderivWithin ℝ (fun z ↦ f z i) S (s, t)‖ ≤ C * ρ s) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ f S (s, t) ∧
      ‖f (s, t) - a‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ B * ρ s := by
  classical
  choose C hC hTail using hComp
  let B : ℝ := 1 + ∑ i, C i
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ ↦ (hC i).le)
  have hCB (i : ι) : C i ≤ B :=
    (Finset.single_le_sum (fun j _ ↦ (hC j).le) (Finset.mem_univ i)).trans (by dsimp [B]; linarith)
  have hT : ∀ᶠ s in ℓ, ∀ i t, t ∈ Width →
      DifferentiableWithinAt ℝ (fun z ↦ f z i) S (s, t) ∧
      ‖f (s, t) i - a i‖ + ‖fderivWithin ℝ (fun z ↦ f z i) S (s, t)‖ ≤ C i * ρ s :=
    Filter.eventually_all.2 hTail
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hT, hρ] with s hs hrate
  intro t ht
  let z : Point := (s, t)
  let D := fun i ↦ fderivWithin ℝ (fun w ↦ f w i) S z
  have hd (i : ι) : DifferentiableWithinAt ℝ (fun w ↦ f w i) S z := (hs i t ht).1
  have hF : HasFDerivWithinAt f (ContinuousLinearMap.pi D) S z :=
    hasFDerivWithinAt_pi.2 fun i ↦ (hd i).hasFDerivWithinAt
  have hn : 0 ≤ B * ρ s := mul_nonneg hB.le hrate
  have hv : ‖f z - a‖ ≤ B * ρ s := by
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro i
    exact ((le_add_of_nonneg_right (norm_nonneg (D i))).trans (hs i t ht).2).trans
      (mul_le_mul_of_nonneg_right (hCB i) hrate)
  have hD (i : ι) : ‖D i‖ ≤ B * ρ s :=
    ((le_add_of_nonneg_left (norm_nonneg (f z i - a i))).trans (hs i t ht).2).trans
      (mul_le_mul_of_nonneg_right (hCB i) hrate)
  have hdf : ‖fderivWithin ℝ f S z‖ ≤ B * ρ s := by
    rw [hF.fderivWithin (uniqueDiffOn_closedStrip z ht)]
    apply ContinuousLinearMap.opNorm_le_bound _ hn
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hn (norm_nonneg v))).2
    intro i
    exact ((D i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg v))
  exact ⟨hF.differentiableWithinAt, (add_le_add hv hdf).trans (by ring_nf; exact le_rfl)⟩

end JainFirst.Native.StripAnalysis
