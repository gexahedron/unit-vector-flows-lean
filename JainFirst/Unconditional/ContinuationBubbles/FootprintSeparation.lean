module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Lattice

/-! Local bubble energy can be charged only on genuinely disjoint regions of
the original sequence. Here the maps are original affine rescalings, so a
child with smaller scale occupies a shrinking neighborhood of the recorded
attachment point in its parent chart. -/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- The original source footprint of a bubble chart. The signed scale
allows the physical upper boundary reading to rotate by pi. -/
def affineFootprint (c : ℂ) (scale : ℝ) (A : Set ℂ) : Set ℂ :=
  (fun z : ℂ ↦ c + (scale : ℂ) * z) '' A

theorem affineFootprint_nested_readback {a b : ℂ} {r s : ℝ} (hr : r ≠ 0) (B : Set ℂ) :
    affineFootprint b s B =
      affineFootprint a r (affineFootprint ((b - a) / (r : ℂ)) (s / r) B) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  unfold affineFootprint
  rw [Set.image_image]
  congr 1
  funext z
  simp only [Complex.ofReal_div]
  field_simp
  ring

/-- A bounded child test region lies in any chosen parent-coordinate
neighborhood of the attachment point once the true relative scale vanishes. -/
theorem affineFootprint_child_subset_eventually {a : ℂ} {B : Set ℂ}
    (hB : Bornology.IsBounded B) {b : ℕ → ℂ} {s : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, affineFootprint (b n) (s n) B ⊆ ball a δ := by
  obtain ⟨R,hR⟩ := hB.subset_closedBall (0 : ℂ)
  let C := |R| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' (z : ℂ) (hz : z ∈ B) : ‖z‖ ≤ C := by
    have h := hR hz
    rw [mem_closedBall,dist_zero_right] at h
    exact h.trans ((le_abs_self R).trans (by dsimp [C]; linarith))
  have hca : ∀ᶠ n in atTop, b n ∈ ball a (δ/2) :=
    hb.eventually (ball_mem_nhds _ (by positivity))
  have hsa : ∀ᶠ n in atTop, s n ∈ ball 0 (δ/(2*C)) :=
    hs.eventually (ball_mem_nhds _ (by positivity))
  filter_upwards [hca,hsa] with n hbn hsn
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_ball,dist_eq_norm]
  rw [mem_ball,dist_eq_norm] at hbn
  rw [mem_ball,Real.dist_eq, sub_zero] at hsn
  have hp : ‖(s n : ℂ) * z‖ < δ/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      |s n| * ‖z‖ ≤ |s n| * C := mul_le_mul_of_nonneg_left (hC' z hz) (abs_nonneg _)
      _ < (δ / (2*C)) * C := mul_lt_mul_of_pos_right hsn hC
      _ = δ / 2 := by field_simp
  calc
    ‖b n + (s n : ℂ) * z - a‖ = ‖(b n - a) + (s n : ℂ) * z‖ := by congr 1; ring
    _ ≤ ‖b n - a‖ + ‖(s n : ℂ) * z‖ := norm_add_le _ _
    _ < δ := by linarith

/-- For a nested pair, trimming a neighborhood of the child's *actual*
attachment point from the parent's test set makes their source footprints
disjoint. Thus the parent and child may be charged separately despite the
two original rescaling centres tending to the same physical point. -/
theorem affineFootprint_disjoint_child_eventually
    {A B : Set ℂ} {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (hA : Disjoint A (ball p δ))
    (hB : Bornology.IsBounded B) {a b : ℕ → ℂ} {r s : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hcentre : Tendsto (fun n ↦ (b n - a n) / (r n : ℂ)) atTop (𝓝 p))
    (hscale : Tendsto (fun n ↦ s n / r n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Disjoint (affineFootprint (a n) (r n) A) (affineFootprint (b n) (s n) B) := by
  have hChild := affineFootprint_child_subset_eventually hB hcentre hscale hδ
  filter_upwards [hr,hChild] with n hn hchild
  rw [affineFootprint_nested_readback (a := a n) (b := b n) (r := r n) (s := s n) hn B]
  have hi : Injective (fun z : ℂ ↦ a n + (r n : ℂ) * z) := by
    intro z z' hh
    have hrC : (r n : ℂ) ≠ 0 := by exact_mod_cast hn
    apply mul_left_cancel₀ hrC
    exact add_left_cancel hh
  apply Set.disjoint_left.2
  rintro q ⟨z,hz,rfl⟩ ⟨z',hz',heq⟩
  exact Set.disjoint_left.1 (hA.mono_right hchild) hz (hi heq ▸ hz')

/-- Source centres whose physical separation dominates the larger
of their two scales have disjoint footprints on every pair of bounded test
sets. This includes distinct roots and scale-separated branches without
a finite attaching coordinate. -/
theorem affineFootprint_disjoint_distant_eventually
    {A B : Set ℂ} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    {a b : ℕ → ℂ} {r s : ℕ → ℝ}
    (hfar : Tendsto (fun n ↦ dist (a n) (b n) / max |r n| |s n|) atTop atTop) :
    ∀ᶠ n in atTop, Disjoint (affineFootprint (a n) (r n) A)
      (affineFootprint (b n) (s n) B) := by
  obtain ⟨R,hR⟩ := hA.subset_closedBall (0 : ℂ)
  obtain ⟨S,hS⟩ := hB.subset_closedBall (0 : ℂ)
  let C := max |R| |S| + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    ((abs_nonneg _).trans (le_max_left _ _)) zero_lt_one
  have hRA (z : ℂ) (hz : z ∈ A) : ‖z‖ ≤ C := by
    have h := hR hz
    rw [mem_closedBall,dist_zero_right] at h
    exact h.trans ((le_abs_self _).trans ((le_max_left _ _).trans (by dsimp [C]; linarith)))
  have hSB (z : ℂ) (hz : z ∈ B) : ‖z‖ ≤ C := by
    have h := hS hz
    rw [mem_closedBall,dist_zero_right] at h
    exact h.trans ((le_abs_self _).trans ((le_max_right _ _).trans (by dsimp [C]; linarith)))
  filter_upwards [(tendsto_atTop.1 hfar) (2*C+1)] with n hn
  let t := max |r n| |s n|
  have ht : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h ((abs_nonneg _).trans (le_max_left _ _))
    change 2*C+1 ≤ dist (a n) (b n) / t at hn
    rw [he, div_zero] at hn
    linarith
  have hd : (2*C+1) * t ≤ dist (a n) (b n) := (le_div_iff₀ ht).1 hn
  apply Set.disjoint_left.2
  rintro w ⟨z,hz,rfl⟩ ⟨z',hz',heq⟩
  have hx : dist (a n) (a n + (r n : ℂ) * z) ≤ t*C := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (le_max_left _ _) (hRA _ hz) (norm_nonneg _) ht.le
  have hy : dist (b n + (s n : ℂ) * z') (b n) ≤ t*C := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (le_max_right _ _) (hSB _ hz') (norm_nonneg _) ht.le
  change b n + (s n : ℂ) * z' = a n + (r n : ℂ) * z at heq
  rw [heq] at hy
  have htri := (dist_triangle (a n) (a n + (r n : ℂ) * z) (b n)).trans (add_le_add hx hy)
  linarith [mul_add (2*C) 1 t, ht]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.affineFootprint_nested_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.affineFootprint_nested_readback

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.affineFootprint_child_subset_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.affineFootprint_child_subset_eventually

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.affineFootprint_disjoint_child_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.affineFootprint_disjoint_child_eventually


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.affineFootprint_disjoint_distant_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.affineFootprint_disjoint_distant_eventually
