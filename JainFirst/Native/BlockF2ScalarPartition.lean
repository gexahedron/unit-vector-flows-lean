module

public import JainFirst.NativeInterface.V2.Strips
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth squared cutoffs for the closed strip

Compactness gives finitely many subordinate bumps on a compact core.
A smooth scalar correction outside the closed strip permits normalizing
any covering family without enlarging any cutoff's support.
-/

public noncomputable section

open Function Set
open scoped BigOperators ContDiff Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Point" => (ℝ × ℝ)

/-- A compact core and an open patch cover admit finitely many smooth subordinate
cutoffs, with at least one cutoff identically one near every core point. -/
theorem exists_finite_compactCore_cutoffs {ι : Type} {K : Set Point} (hK : IsCompact K)
    (U : ι → Set Point) (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ (F : Finset K) (index : K → ι) (χ : K → Point → ℝ),
      (∀ x ∈ F, ContDiff ℝ ∞ (χ x) ∧ range (χ x) ⊆ Icc 0 1 ∧
        HasCompactSupport (χ x) ∧ tsupport (χ x) ⊆ U (index x)) ∧
      ∀ z ∈ K, ∃ x ∈ F, z ∈ interior ((χ x) ⁻¹' {1}) := by
  classical
  have hex (x : K) : ∃ i, x.val ∈ U i := mem_iUnion.mp (hcover x.property)
  choose index hindex using hex
  have hcut (x : K) := (isCompact_singleton (x := x.val)).exists_contDiff_cutoff_eventuallyEq_one
    (hU (index x)) (singleton_subset_iff.mpr (hindex x))
  choose χ hχ hrange h1 hcomp hsupp using hcut
  let O := fun x : K ↦ interior ((χ x) ⁻¹' {1})
  have hnear (x : K) : x.val ∈ O x :=
    mem_interior_iff_mem_nhds.2 (h1 x x.val (mem_singleton _))
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover O (fun _ ↦ isOpen_interior)
    (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hnear ⟨z, hz⟩⟩)
  refine ⟨F, index, χ, fun x _ ↦ ⟨hχ x, hrange x, hcomp x, hsupp x⟩, fun z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hF hz)
  obtain ⟨hin, hzx⟩ := mem_iUnion.mp hx
  exact ⟨x, hin, hzx⟩

private def exteriorStripWeight (z : Point) : ℝ :=
  expNegInvGlue (-z.2) + expNegInvGlue (z.2 - 1)

private theorem exteriorStripWeight_zero {z : Point} (hz : z ∈ Floer.closedStrip) :
    exteriorStripWeight z = 0 := by
  unfold exteriorStripWeight
  rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hz.1),
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz.2), add_zero]

private theorem exteriorStripWeight_pos {z : Point} (hz : z ∉ Floer.closedStrip) :
    0 < exteriorStripWeight z := by
  change ¬ (0 ≤ z.2 ∧ z.2 ≤ 1) at hz
  unfold exteriorStripWeight
  rcases not_and_or.mp hz with h | h
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (neg_pos.mpr (lt_of_not_ge h)))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (sub_pos.mpr (lt_of_not_ge h)))

/-- A finite covering family of smooth cutoffs can be normalized to an exact
squared partition on the closed strip while preserving all support inclusions. -/
theorem exists_normalized_strip_cutoffs {ι : Type} [Fintype ι]
    (φ : ι → Point → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hcover : ∀ z ∈ Floer.closedStrip, ∃ i, φ i z ≠ 0) :
    ∃ χ : ι → Point → ℝ, (∀ i, ContDiff ℝ ∞ (χ i) ∧ tsupport (χ i) ⊆ tsupport (φ i)) ∧
      ∀ z ∈ Floer.closedStrip, ∑ i, (χ i z)^2 = 1 := by
  classical
  let H := fun z : Point ↦ (∑ i, (φ i z)^2) + exteriorStripWeight z
  have hsum (z : Point) : 0 ≤ ∑ i, (φ i z)^2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH (z : Point) : 0 < H z := by
    by_cases hz : z ∈ Floer.closedStrip
    · obtain ⟨i, hi⟩ := hcover z hz
      unfold H
      rw [exteriorStripWeight_zero hz, add_zero]
      exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f := fun j ↦ (φ j z)^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    · exact add_pos_of_nonneg_of_pos (hsum z) (exteriorStripWeight_pos hz)
  have hExt : ContDiff ℝ ∞ exteriorStripWeight := by
    unfold exteriorStripWeight
    exact (expNegInvGlue.contDiff.comp contDiff_snd.neg).add
      (expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_const))
  have hHd : ContDiff ℝ ∞ H := ((ContDiff.sum (fun i _ ↦ (hφ i).pow 2))).add hExt
  have hinv : ContDiff ℝ ∞ (fun z ↦ (Real.sqrt (H z))⁻¹) :=
    (hHd.sqrt (fun z ↦ (hH z).ne')).inv (fun z ↦ (Real.sqrt_pos.2 (hH z)).ne')
  let χ := fun (i : ι) z ↦ φ i z * (Real.sqrt (H z))⁻¹
  refine ⟨χ, fun i ↦ ⟨(hφ i).mul hinv, closure_mono ?_⟩, fun z hz ↦ ?_⟩
  · intro z hz hzero
    exact hz (by simp [χ, hzero])
  · simp only [χ, mul_pow, ← Finset.sum_mul, inv_pow, Real.sq_sqrt (hH z).le]
    have hsumH : ∑ i, (φ i z)^2 = H z := by simp only [H, exteriorStripWeight_zero hz, add_zero]
    rw [hsumH, mul_inv_cancel₀ (hH z).ne']

end JainFirst.Native.Slice.Block
