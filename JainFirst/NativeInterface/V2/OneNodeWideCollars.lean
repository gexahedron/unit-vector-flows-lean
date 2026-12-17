module

public import JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.StableStripEnds

/-! The entire fixed-width neck is separated from the external end supports. -/

open Complex Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

/-- The positive Cayley-coordinate gap between the two input marks. -/
def oneNodeCayleyGap : ℝ := separation

theorem oneNodeCayleyGap_pos : 0 < oneNodeCayleyGap := separation_pos

theorem oneNodeCayleyOffset_eq_rootCoordinate : oneNodeCayleyOffset = oneNodeRootCoordinate := by
  unfold oneNodeCayleyOffset oneNodeRootCoordinate
  rfl

private abbrev mark := normalizedTriangle.puncture
private abbrev gap (i j : Fin 3) : ℝ := dist (mark i) (mark j)

private theorem gap_pos {i j : Fin 3} (hij : i ≠ j) : 0 < gap i j :=
  dist_pos.mpr fun h ↦ hij (puncture_inj normalizedTriangle h)

private theorem gap_le_two (i j : Fin 3) : gap i j ≤ 2 := by
  have h := dist_triangle (mark i) 0 (mark j)
  rw [dist_zero_right, dist_zero_left, mem_sphere_zero_iff_norm.mp
    (normalizedTriangle.puncture_mem_discBoundary i), mem_sphere_zero_iff_norm.mp
    (normalizedTriangle.puncture_mem_discBoundary j)] at h
  linarith

private theorem chordSq_symm {n : ℕ} (d : PolygonDomain n) (i j : Fin (n + 1)) :
    chordSq d i j = chordSq d j i := by
  simp only [chordSq, Complex.normSq_eq_norm_sq, norm_sub_rev]

private theorem two_inv_chord_le_cutoffWeight {n : ℕ} (d : PolygonDomain n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    2 * (chordSq d i j)⁻¹ ≤ cutoffWeight d := by
  let A (k : Fin (n + 1)) : ℝ := ∑ l, (chordSq d k l)⁻¹
  have hA (k : Fin (n + 1)) : 0 ≤ A k :=
    Finset.sum_nonneg fun l _ ↦ inv_nonneg.mpr (Complex.normSq_nonneg _)
  have hi : (chordSq d i j)⁻¹ ≤ A i := Finset.single_le_sum
    (fun l _ ↦ inv_nonneg.mpr (Complex.normSq_nonneg (d.puncture i - d.puncture l)))
    (Finset.mem_univ j)
  have hj : (chordSq d i j)⁻¹ ≤ A j := by
    rw [chordSq_symm]
    exact Finset.single_le_sum
      (fun l _ ↦ inv_nonneg.mpr (Complex.normSq_nonneg (d.puncture j - d.puncture l)))
      (Finset.mem_univ i)
  have hsum : A i + A j ≤ ∑ k, A k := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin (n + 1)))) (fun k _ _ ↦ hA k)
    have hmem : i ∉ ({j} : Finset (Fin (n + 1))) := by simpa using hij
    rw [Finset.sum_insert hmem, Finset.sum_singleton] at h
    exact h
  have hgap : 0 ≤ ∑ k, (angularGap d k)⁻¹ := Finset.sum_nonneg
    fun k _ ↦ inv_nonneg.mpr (angularGap_pos d k).le
  change 2 * (chordSq d i j)⁻¹ ≤ 1 + (∑ k, (angularGap d k)⁻¹) + ∑ k, A k
  linarith

private theorem radius_le_gap_sq {i j : Fin 3} (hij : i ≠ j) :
    32 * triangleRadius ≤ gap i j ^ 2 := by
  have h := stableEndRadius_le_of_inv_le normalizedTriangle
    (a := gap i j ^ 2 / 2) (by positivity [gap_pos hij]) (by
      have heq : gap i j ^ 2 = chordSq normalizedTriangle i j := by
        change dist (mark i) (mark j) ^ 2 = chordSq normalizedTriangle i j
        rw [dist_eq_norm, chordSq, Complex.normSq_eq_norm_sq]
      rw [heq, inv_div]
      simpa only [div_eq_mul_inv] using two_inv_chord_le_cutoffWeight normalizedTriangle hij)
  linarith

private theorem radius_le_gap_mul {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) :
    32 * triangleRadius ≤ gap i j * gap k l := by
  rcases le_total (gap i j) (gap k l) with h | h
  · exact (radius_le_gap_sq hij).trans (by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left h (gap_pos hij).le)
  · exact (radius_le_gap_sq hkl).trans (by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right h (gap_pos hkl).le)

private theorem scaled_gap_le_dist {i j : Fin 3} (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) :
    (13 / 16 : ℝ) * gap i j ≤ dist z (mark j) := by
  have hg := radius_le_gap_sq hij
  have hcmp := mul_le_mul_of_nonneg_left (gap_le_two i j) (gap_pos hij).le
  have hz' := mem_closedBall.mp hz.1
  have hd := dist_triangle (mark i) z (mark j)
  rw [dist_comm (mark i) z] at hd
  nlinarith only [hg, hcmp, hz', hd]

private theorem centered_norm_mul (x : ℝ) {z : ℂ} (h1 : z ≠ 1) :
    ‖inverseCayley z - (x : ℂ)‖ * ‖1 - z‖ =
      ‖(x : ℂ) + I‖ * dist z (realCayley x) := by
  have hx : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr h1.symm
  have heq : (inverseCayley z - (x : ℂ)) * (1 - z) =
      ((x : ℂ) + I) * (z - realCayley x) := by
    unfold inverseCayley realCayley cayley
    field_simp
    ring
  simpa only [norm_mul, dist_eq_norm] using congrArg norm heq

private theorem cayley_dist_one_mul (x : ℝ) :
    dist (realCayley x) 1 * ‖(x : ℂ) + I‖ = 2 := by
  have hx : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have heq : 1 - realCayley x = 2 * I / ((x : ℂ) + I) := by
    unfold realCayley cayley
    field_simp
    ring
  rw [dist_comm, dist_eq_norm, heq, norm_div, norm_mul, norm_I, mul_one,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  norm_num

private theorem one_le_norm_real_add_I (x : ℝ) : 1 ≤ ‖(x : ℂ) + I‖ := by
  have hi : ((x : ℂ) + I).im = 1 := by simp
  rw [← hi]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

private theorem norm_one_sub_mark (i : Fin 3) : ‖1 - mark i‖ = gap i 0 := by
  change ‖1 - mark i‖ = dist (mark i) (normalizedTriangle.puncture 0)
  rw [← dist_eq_norm, triangle_puncture_0, dist_comm]

private theorem gap_relation {i j : Fin 3} (hi : i ≠ 0) {x y : ℝ}
    (hx : mark i = realCayley x) (hy : mark j = realCayley y)
    (hsep : |x - y| = separation) :
    separation * gap i 0 = ‖(y : ℂ) + I‖ * gap i j := by
  have hne : mark i ≠ 1 := fun he ↦ hi (puncture_inj normalizedTriangle
    (he.trans triangle_puncture_0.symm))
  have hnorm : ‖inverseCayley (mark i) - (y : ℂ)‖ = separation := by
    rw [hx]
    change ‖inverseCayley (cayley (x : ℂ)) - (y : ℂ)‖ = separation
    rw [inverseCayley_cayley (show 0 ≤ ((x : ℂ)).im by simp), ← ofReal_sub, norm_real,
      Real.norm_eq_abs, hsep]
  have h := centered_norm_mul y hne
  rwa [hnorm, norm_one_sub_mark, ← hy] at h

private theorem collar_centered_lt_gap_quarter {i j : Fin 3} (hi : i ≠ 0) (hij : i ≠ j)
    {x y : ℝ} (hx : mark i = realCayley x) (hy : mark j = realCayley y)
    (hsep : |x - y| = separation) {z : ℂ} (hz : z ∈ oneNodeOuterCollar i) :
    ‖inverseCayley z - (x : ℂ)‖ < separation / 4 := by
  have h1 := childCollar_ne_one hi hz
  have hK : gap i 0 * ‖(x : ℂ) + I‖ = 2 := by
    simpa only [gap, triangle_puncture_0, hx] using cayley_dist_one_mul x
  have hden : (13 / 16 : ℝ) * gap i 0 ≤ ‖1 - z‖ := by
    simpa only [triangle_puncture_0, dist_comm z 1, dist_eq_norm] using scaled_gap_le_dist hi hz
  have hlo : (4 * ‖inverseCayley z - (x : ℂ)‖) * ‖1 - z‖ ≤ (3 / 4 : ℝ) * gap i j := by
    calc
      (4 * ‖inverseCayley z - (x : ℂ)‖) * ‖1 - z‖ =
          4 * (‖(x : ℂ) + I‖ * dist z (mark i)) := by
        rw [mul_assoc, centered_norm_mul x h1, ← hx]
      _ ≤ 4 * (‖(x : ℂ) + I‖ * (3 * triangleRadius)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.1) (norm_nonneg _))
          (by norm_num)
      _ = (3 / 8 : ℝ) * (32 * triangleRadius) * ‖(x : ℂ) + I‖ := by ring
      _ ≤ (3 / 8 : ℝ) * (gap i 0 * gap i j) * ‖(x : ℂ) + I‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radius_le_gap_mul hi hij)
          (by norm_num)) (norm_nonneg _)
      _ = (3 / 8 : ℝ) * (gap i 0 * ‖(x : ℂ) + I‖) * gap i j := by ring
      _ = (3 / 4 : ℝ) * gap i j := by rw [hK]; ring
  have hhi : (3 / 4 : ℝ) * gap i j < separation * ‖1 - z‖ := by
    calc
      (3 / 4 : ℝ) * gap i j < (13 / 16 : ℝ) * gap i j := by linarith [gap_pos hij]
      _ ≤ (13 / 16 : ℝ) * (‖(y : ℂ) + I‖ * gap i j) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (one_le_norm_real_add_I y) (gap_pos hij).le) (by norm_num)
      _ = (13 / 16 : ℝ) * (separation * gap i 0) := by rw [gap_relation hi hx hy hsep]
      _ = separation * ((13 / 16 : ℝ) * gap i 0) := by ring
      _ ≤ separation * ‖1 - z‖ := mul_le_mul_of_nonneg_left hden separation_pos.le
  linarith [lt_of_mul_lt_mul_right (hlo.trans_lt hhi) (norm_nonneg (1 - z))]

private theorem collar_one_offset_small {z : ℂ} (hz : z ∈ oneNodeOuterCollar 1) :
    ‖oneNodeRootCoordinate z‖ < separation / 4 := by
  apply collar_centered_lt_gap_quarter (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (1 : Fin 3) ≠ 2) triangle_puncture_1 triangle_puncture_2 _ hz
  rw [abs_sub_comm]
  exact abs_of_pos separation_pos

private theorem collar_two_centered_small {z : ℂ} (hz : z ∈ oneNodeOuterCollar 2) :
    ‖inverseCayley z - (b : ℂ)‖ < separation / 4 :=
  collar_centered_lt_gap_quarter (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
    triangle_puncture_2 triangle_puncture_1 (abs_of_pos separation_pos) hz

private theorem norm_b_sub_a : ‖(b : ℂ) - (a : ℂ)‖ = separation := by
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  exact abs_of_pos separation_pos

private theorem collar_zero_offset_large {z : ℂ} (hz : z ∈ oneNodeOuterCollar 0) (h1 : z ≠ 1) :
    separation < ‖oneNodeRootCoordinate z‖ := by
  have hden : ‖1 - z‖ ≤ 3 * triangleRadius := by
    simpa only [triangle_puncture_0, dist_comm z 1, dist_eq_norm] using mem_closedBall.mp hz.1
  have hrel := gap_relation (by decide : (2 : Fin 3) ≠ 0) triangle_puncture_2 triangle_puncture_1
    (abs_of_pos separation_pos)
  have hupper : separation * ‖1 - z‖ ≤ (3 / 16 : ℝ) * (‖(a : ℂ) + I‖ * gap 0 1) := by
    calc
      separation * ‖1 - z‖ ≤ separation * (3 * triangleRadius) :=
        mul_le_mul_of_nonneg_left hden separation_pos.le
      _ = (3 / 32 : ℝ) * separation * (32 * triangleRadius) := by ring
      _ ≤ (3 / 32 : ℝ) * separation * (gap 0 1 * gap 2 0) :=
        mul_le_mul_of_nonneg_left (radius_le_gap_mul (by decide) (by decide)) (by positivity [separation_pos])
      _ = (3 / 32 : ℝ) * (‖(a : ℂ) + I‖ * gap 0 1) * gap 2 1 := by
        rw [show (3 / 32 : ℝ) * separation * (gap 0 1 * gap 2 0) =
          (3 / 32 : ℝ) * gap 0 1 * (separation * gap 2 0) by ring, hrel]
        ring
      _ ≤ (3 / 32 : ℝ) * (‖(a : ℂ) + I‖ * gap 0 1) * 2 :=
        mul_le_mul_of_nonneg_left (gap_le_two 2 1) (by positivity [gap_pos (by decide : (0 : Fin 3) ≠ 1)])
      _ = (3 / 16 : ℝ) * (‖(a : ℂ) + I‖ * gap 0 1) := by ring
  have hdist := scaled_gap_le_dist (by decide : (0 : Fin 3) ≠ 1) hz
  have hlower : (13 / 16 : ℝ) * (‖(a : ℂ) + I‖ * gap 0 1) ≤
      ‖oneNodeRootCoordinate z‖ * ‖1 - z‖ := by
    rw [← oneNodeCayleyOffset_eq_rootCoordinate, offset_norm_mul h1]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hdist (norm_nonneg ((a : ℂ) + I))
  have hpos : 0 < ‖(a : ℂ) + I‖ * gap 0 1 :=
    mul_pos (zero_lt_one.trans_le (one_le_norm_real_add_I a)) (gap_pos (by decide))
  exact lt_of_mul_lt_mul_right (hupper.trans_lt (lt_of_lt_of_le (by linarith) hlower)) (norm_nonneg _)

/-- Both enlarged root external collars are outside the fixed neck support. -/
theorem oneNodeRootOuterCollar_above_neck {i : Fin 3} (hi : i ≠ 1) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) (h1 : z ≠ 1) :
    3 * oneNodeCayleyGap / 4 < ‖oneNodeRootCoordinate z‖ := by
  have hi' : i = 0 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact (hi rfl).elim
    · exact Or.inr rfl
  change 3 * separation / 4 < ‖oneNodeRootCoordinate z‖
  rcases hi' with rfl | rfl
  · linarith [collar_zero_offset_large hz h1, separation_pos]
  · have htri := norm_sub_le (oneNodeRootCoordinate z) (inverseCayley z - (b : ℂ))
    have heq : oneNodeRootCoordinate z - (inverseCayley z - (b : ℂ)) = (b : ℂ) - (a : ℂ) := by
      change (inverseCayley z - (a : ℂ)) - (inverseCayley z - (b : ℂ)) = _
      ring
    rw [heq, norm_b_sub_a] at htri
    linarith [collar_two_centered_small hz]

/-- Both enlarged child external collars are below the fixed neck support. -/
theorem oneNodeChildOuterCollar_below_neck {i : Fin 3} (hi : i ≠ 0) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) :
    ‖oneNodeRootCoordinate z‖ < 5 * oneNodeCayleyGap / 4 := by
  have hi' : i = 1 ∨ i = 2 := by
    fin_cases i
    · exact (hi rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  change ‖oneNodeRootCoordinate z‖ < 5 * separation / 4
  rcases hi' with rfl | rfl
  · linarith [collar_one_offset_small hz, separation_pos]
  · have htri := norm_add_le (inverseCayley z - (b : ℂ)) ((b : ℂ) - (a : ℂ))
    have heq : (inverseCayley z - (b : ℂ)) + ((b : ℂ) - (a : ℂ)) = oneNodeRootCoordinate z := by
      change _ = inverseCayley z - (a : ℂ)
      ring
    rw [heq, norm_b_sub_a] at htri
    linarith [collar_two_centered_small hz]

end JainFirst.NativeInterface.V2
