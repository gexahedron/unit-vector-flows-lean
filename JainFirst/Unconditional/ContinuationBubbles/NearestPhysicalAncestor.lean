module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalScaleTree
public import Mathlib.Order.WellFounded

/-! Two finite-attached ancestors of the same native chart cannot be
distant: both of their centers are at bounded relative distance from
the actual child. Compatibility then makes its ancestors a chain.
The nearest actual ancestor is therefore unambiguous. -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*}

theorem nativeAffineParent_eventual_distance
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i k : ι}
    (h : NativeAffineParent c r Z k i) (hr : ∀ᶠ n in atTop, r i n ≠ 0) :
    ∃ C > 0, ∀ᶠ n in atTop, dist (c k n) (c i n) ≤ C * |r i n| := by
  obtain ⟨z,_,hz,_⟩ := h
  let C := ‖z‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have he := (hz.norm).eventually (Iio_mem_nhds (show ‖z‖ < C by dsimp [C]; linarith))
  refine ⟨C,hC,?_⟩
  filter_upwards [hr,he] with n hR hN
  have hrabs : 0 < |r i n| := abs_pos.2 hR
  change ‖(c k n - c i n) / (r i n : ℂ)‖ < C at hN
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs] at hN
  rw [dist_eq_norm]
  exact ((div_lt_iff₀ hrabs).1 hN).le

/-- Finite attaching ancestors cannot satisfy the physical distant branch. -/
theorem nativeAffineParents_not_distant
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j k : ι}
    (hnz : ∀ t, ∀ᶠ n in atTop, r t n ≠ 0)
    (hi : NativeAffineParent c r Z k i) (hj : NativeAffineParent c r Z k j) :
    ¬ Tendsto (fun n ↦ dist (c i n) (c j n) / max |r i n| |r j n|) atTop atTop := by
  intro hfar
  obtain ⟨Ci,hCi,hdi⟩ := nativeAffineParent_eventual_distance hi (hnz i)
  obtain ⟨Cj,hCj,hdj⟩ := nativeAffineParent_eventual_distance hj (hnz j)
  have hbig := (tendsto_atTop.1 hfar) (Ci + Cj + 1)
  obtain ⟨n,⟨⟨hn,hni⟩,hnj⟩,hR⟩ := (((hbig.and hdi).and hdj).and (hnz i)).exists
  let d := max |r i n| |r j n|
  have hd : 0 < d := (abs_pos.2 hR).trans_le (le_max_left _ _)
  have hplus : (Ci + Cj + 1) * d ≤ dist (c i n) (c j n) := (le_div_iff₀ hd).1 hn
  rw [dist_comm (c k n) (c i n)] at hni
  have hbound : dist (c i n) (c j n) ≤ (Ci+Cj)*d := by
    calc
      _ ≤ dist (c i n) (c k n) + dist (c k n) (c j n) := dist_triangle _ _ _
      _ ≤ Ci*|r i n| + Cj*|r j n| := add_le_add hni hnj
      _ ≤ Ci*d + Cj*d := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hCi.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hCj.le)
      _ = _ := (add_mul _ _ _).symm
  nlinarith [add_mul (Ci+Cj) 1 d]

theorem nativeAffineParents_comparable
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j k : ι}
    (hnz : ∀ t, ∀ᶠ n in atTop, r t n ≠ 0)
    (hPair : ∀ i j, i ≠ j → BubbleChartPair c r Z i j)
    (hi : NativeAffineParent c r Z k i) (hj : NativeAffineParent c r Z k j) :
    i = j ∨ NativeAffineParent c r Z i j ∨ NativeAffineParent c r Z j i := by
  by_cases h : i = j
  · exact Or.inl h
  rcases hPair i j h with hd | ⟨z,hz,hcap,hscale⟩ | ⟨z,hz,hcap,hscale⟩
  · exact False.elim (nativeAffineParents_not_distant hnz hi hj hd)
  · exact Or.inr (Or.inr ⟨z,hz,hcap,hscale⟩)
  · exact Or.inr (Or.inl ⟨z,hz,hcap,hscale⟩)

/-- The nearest represented ancestor is unique. Every other represented
ancestor lies strictly outside it; thus an adjacent-neck argument cannot
hide an already represented intermediate ancestor. -/
theorem exists_unique_nearest_native_ancestor [Finite ι]
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {k : ι}
    (hnz : ∀ t, ∀ᶠ n in atTop, r t n ≠ 0)
    (hPair : ∀ i j, i ≠ j → BubbleChartPair c r Z i j)
    (h : ∃ i, NativeAffineParent c r Z k i) :
    ∃! j, NativeAffineParent c r Z k j ∧
      ∀ i, NativeAffineParent c r Z k i → i ≠ j → NativeAffineParent c r Z j i := by
  let S : Set ι := {i | NativeAffineParent c r Z k i}
  obtain ⟨j,hj,hmin⟩ := (nativeAffineParent_wellFounded (c := c) (Z := Z) hnz).has_min S h
  refine ⟨j,⟨hj,?_⟩,?_⟩
  · intro i hi hij
    rcases nativeAffineParents_comparable hnz hPair hi hj with he | he | he
    · exact False.elim (hij he)
    · exact False.elim (hmin i hi he)
    · exact he
  · intro i hi
    by_contra hij
    exact hmin i hi.1 (hi.2 j hj (Ne.symm hij))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_eventual_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_eventual_distance

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeAffineParents_not_distant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeAffineParents_not_distant

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeAffineParents_comparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeAffineParents_comparable

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_unique_nearest_native_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_unique_nearest_native_ancestor
