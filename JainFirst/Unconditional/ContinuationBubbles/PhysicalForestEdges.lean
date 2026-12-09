module

public import JainFirst.Unconditional.ContinuationBubbles.NearestPhysicalAncestor

/-! The literal signed physical affine charts admit only the genuine
interior/interior, same-edge boundary/boundary, and mixed boundary/interior
attachment geometries. This excludes fictitious neck cases in the
finite physical tree. -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

variable {ι : Type*}

def NativePlaneClearance (c : ℕ → ℂ) (r : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ (c n).im / |r n|) atTop atTop ∧
    Tendsto (fun n ↦ (1 - (c n).im) / |r n|) atTop atTop

def NativeLiteralEdge (c : ℕ → ℂ) (top : Bool) : Prop :=
  ∀ᶠ n in atTop, (c n).im = if top then 1 else 0

/-- A half-plane center is never finitely attached to a parent whose
actual normalized source exhausts the plane above and below. -/
theorem no_literal_boundary_child_of_native_plane
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    (hPlane : NativePlaneClearance (c j) (r j)) {top : Bool} (hEdge : NativeLiteralEdge (c i) top)
    (hr : ∀ᶠ n in atTop, r j n ≠ 0) :
    ¬ NativeAffineParent c r Z i j := by
  intro h
  obtain ⟨C,hC,hD⟩ := nativeAffineParent_eventual_distance h hr
  have hLarge : ∀ᶠ n in atTop,
      C + 1 ≤ (if top then 1 - (c j n).im else (c j n).im) / |r j n| := by
    cases top
    · simpa only [Bool.false_eq_true, ite_false] using (tendsto_atTop.1 hPlane.1 (C+1))
    · simpa only [ite_true] using (tendsto_atTop.1 hPlane.2 (C+1))
  obtain ⟨n,⟨⟨hd,he⟩,hh⟩,hn⟩ := (((hD.and hEdge).and hLarge).and hr).exists
  have hdist := (Complex.abs_im_le_norm (c i n - c j n)).trans (by simpa only [dist_eq_norm] using hd)
  rw [Complex.sub_im,he] at hdist
  have hle : (if top then 1 - (c j n).im else (c j n).im) ≤ C*|r j n| := by
    cases top
    · simpa only [Bool.false_eq_true,ite_false,zero_sub,abs_neg] using (le_abs_self _).trans
        (show |(c j n).im| ≤ C*|r j n| by simpa only [Bool.false_eq_true,ite_false,zero_sub,abs_neg] using hdist)
    · exact (le_abs_self (1-(c j n).im)).trans (by simpa only [ite_true] using hdist)
  have hpos := abs_pos.2 hn
  have hhi := (le_div_iff₀ hpos).1 hh
  nlinarith [add_mul C 1 |r j n|]

/-- Two finitely attached signed native boundary charts must use the same
physical strip edge. Their absolute signed widths vanish. -/
theorem native_boundary_parent_same_literal_edge
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    {ti tj : Bool} (hi : NativeLiteralEdge (c i) ti) (hj : NativeLiteralEdge (c j) tj)
    (hsmall : Tendsto (r j) atTop (𝓝 0)) (hr : ∀ᶠ n in atTop, r j n ≠ 0)
    (h : NativeAffineParent c r Z i j) : ti = tj := by
  by_contra hne
  obtain ⟨C,hC,hD⟩ := nativeAffineParent_eventual_distance h hr
  have hs : Tendsto (fun n ↦ C*|r j n|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hsmall.abs.const_mul C
  obtain ⟨n,⟨⟨hd,hI⟩,hJ⟩,hS⟩ :=
    (((hD.and hi).and hj).and (hs.eventually (Iio_mem_nhds zero_lt_one))).exists
  have hdist := (Complex.abs_im_le_norm (c i n - c j n)).trans (by simpa only [dist_eq_norm] using hd)
  rw [Complex.sub_im,hI,hJ] at hdist
  have hone : |(if ti then (1 : ℝ) else 0) - (if tj then 1 else 0)| = 1 := by
    cases ti <;> cases tj <;> simp_all
  rw [hone] at hdist
  exact (not_lt_of_ge hdist) hS

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.no_literal_boundary_child_of_native_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.no_literal_boundary_child_of_native_plane

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_parent_same_literal_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_parent_same_literal_edge
