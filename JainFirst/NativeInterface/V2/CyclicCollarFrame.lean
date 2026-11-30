module

public import JainFirst.NativeInterface.V2.ComponentClusterNeighbours
public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.ComponentClusterNeighbours
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.StableExtraction3Automorphisms

/-!
The three cyclic neighbours determine a genuine marked disc gauge. In its
Cayley coordinate all other marks lie in the fixed real interval `[-1,1]`.
The deep collars attached to distinct marks are disjoint by a two-pole
cross-product identity.
-/

open Complex Function Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

private def angleFrom {n : ℕ} (d : PolygonDomain (n + 2)) (i j : Fin (n + 3)) : ℝ :=
  if j < i then d.angle j + 2 * Real.pi - d.angle i else d.angle j - d.angle i

private theorem angleFrom_mem {n : ℕ} (d : PolygonDomain (n + 2)) {i j : Fin (n + 3)}
    (h : j ≠ i) : angleFrom d i j ∈ Ioo 0 (2 * Real.pi) := by
  unfold angleFrom
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    exact ⟨by linarith [d.angle_nonneg j, d.angle_lt i], by linarith [d.ordered hji]⟩
  · rw [ite_eq_right hji]
    have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji) h.symm
    exact ⟨sub_pos.mpr (d.ordered hij), by linarith [d.angle_nonneg i, d.angle_lt j]⟩

private theorem angleFrom_lt {n : ℕ} (d : PolygonDomain (n + 2)) {i j k : Fin (n + 3)}
    (h : cyclicRank i j < cyclicRank i k) : angleFrom d i j < angleFrom d i k := by
  by_cases hj : j < i <;> by_cases hk : k < i
  · simp only [cyclicRank, ite_eq_left hj, ite_eq_left hk] at h
    have hjk : j < k := by simp only [Fin.lt_def] at hj hk ⊢; omega
    simp only [angleFrom, ite_eq_left hj, ite_eq_left hk]
    linarith [d.ordered hjk]
  · simp only [cyclicRank, ite_eq_left hj, ite_eq_right hk] at h
    simp only [Fin.lt_def] at hj hk
    omega
  · simp only [angleFrom, ite_eq_right hj, ite_eq_left hk]
    linarith [d.angle_lt j, d.angle_nonneg k]
  · simp only [cyclicRank, ite_eq_right hj, ite_eq_right hk] at h
    have hjk : j < k := by simp only [Fin.lt_def] at hj hk ⊢; omega
    simpa only [angleFrom, ite_eq_right hj, ite_eq_right hk] using sub_lt_sub_right (d.ordered hjk) (d.angle i)

private theorem rotate_puncture {n : ℕ} (d : PolygonDomain (n + 2)) (i j : Fin (n + 3)) :
    (d.puncture i)⁻¹ * d.puncture j = Complex.exp (((angleFrom d i j : ℝ) : ℂ) * I) := by
  have hturn : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
    simpa only [ofReal_mul, ofReal_ofNat] using Complex.exp_two_pi_mul_I
  change (Complex.exp ((d.angle i : ℂ) * I))⁻¹ * Complex.exp ((d.angle j : ℂ) * I) = _
  unfold angleFrom
  by_cases h : j < i
  · rw [ite_eq_left h, ofReal_sub, sub_mul, Complex.exp_sub, ofReal_add, add_mul,
      Complex.exp_add, hturn, mul_one, div_eq_mul_inv, mul_comm]
  · rw [ite_eq_right h, ofReal_sub, sub_mul, Complex.exp_sub, div_eq_mul_inv, mul_comm]

private def finiteMark {n : ℕ} (d : PolygonDomain (n + 2)) (i j : Fin (n + 3)) : ℝ :=
  boundaryCayleyCoordinate (angleFrom d i j)

private theorem finiteMark_lt {n : ℕ} (d : PolygonDomain (n + 2)) {i j k : Fin (n + 3)}
    (hj : j ≠ i) (hk : k ≠ i) (h : cyclicRank i j < cyclicRank i k) :
    finiteMark d i j < finiteMark d i k :=
  strictMonoOn_boundaryCayleyCoordinate (angleFrom_mem d hj) (angleFrom_mem d hk) (angleFrom_lt d h)

private theorem finiteMark_neighbours_lt {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    finiteMark d i (cyclicNext i) < finiteMark d i (cyclicPrev i) :=
  finiteMark_lt d (cyclicNext_ne i) (cyclicPrev_ne i) (by rw [cyclicRank_next, cyclicRank_prev]; omega)

private def cyclicCollarAffine {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : BoundaryAffine :=
  let scale := 2 / (finiteMark d i (cyclicPrev i) - finiteMark d i (cyclicNext i))
  ⟨scale, div_pos (by norm_num) (sub_pos.mpr (finiteMark_neighbours_lt d i)),
    -1 - scale * finiteMark d i (cyclicNext i)⟩

private theorem cyclicCollarAffine_next {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    (cyclicCollarAffine d i).apply (finiteMark d i (cyclicNext i)) = -1 := by
  unfold BoundaryAffine.apply cyclicCollarAffine
  dsimp only
  ring

private theorem cyclicCollarAffine_prev {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    (cyclicCollarAffine d i).apply (finiteMark d i (cyclicPrev i)) = 1 := by
  have he := div_mul_cancel₀ (2 : ℝ) (sub_ne_zero.mpr (finiteMark_neighbours_lt d i).ne')
  unfold BoundaryAffine.apply cyclicCollarAffine
  dsimp only
  linear_combination he

private theorem cyclicCollarAffine_mark_mem {n : ℕ} (d : PolygonDomain (n + 2)) {i j : Fin (n + 3)}
    (h : j ≠ i) : (cyclicCollarAffine d i).apply (finiteMark d i j) ∈ Icc (-1 : ℝ) 1 := by
  have hmin : cyclicRank i (cyclicNext i) ≤ cyclicRank i j := by
    rw [cyclicRank_next]
    exact cyclicRank_pos h
  have hmax : cyclicRank i j ≤ cyclicRank i (cyclicPrev i) := by
    rw [cyclicRank_prev]
    have hb := cyclicRank_lt i j
    omega
  have h₀ {p q : Fin (n + 3)} (hp : p ≠ i) (hq : q ≠ i) (hc : cyclicRank i p ≤ cyclicRank i q) :
      finiteMark d i p ≤ finiteMark d i q := by
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact (finiteMark_lt d hp hq hlt).le
    · rw [cyclicRank_injective i heq]
  have hmono := (cyclicCollarAffine d i).strictMono_apply.monotone
  exact ⟨(cyclicCollarAffine_next d i) ▸ hmono (h₀ (cyclicNext_ne i) h hmin),
    (cyclicCollarAffine_prev d i) ▸ hmono (h₀ h (cyclicPrev_ne i) hmax)⟩

private theorem mark_norm {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ‖d.puncture i‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary i)

private theorem mark_ne_zero {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : d.puncture i ≠ 0 :=
  norm_pos_iff.1 (mark_norm d i ▸ one_pos)

private def centeredCayley (p z : ℂ) : ℂ := I * (p + z) / (p - z)

private theorem centeredCayley_eq {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    centeredCayley p z = inverseCayley (p⁻¹ * z) := by
  unfold centeredCayley inverseCayley
  rw [show 1 + p⁻¹ * z = p⁻¹ * (p + z) by rw [mul_add, inv_mul_cancel₀ hp],
    show 1 - p⁻¹ * z = p⁻¹ * (p - z) by rw [mul_sub, inv_mul_cancel₀ hp],
    mul_left_comm I, mul_div_mul_left _ _ (inv_ne_zero hp)]

/-- The ordered puncture indices defining the collar frame. -/
def cyclicCollarFrameIndex {n : ℕ} (i : Fin (n + 3)) : Fin 3 → Fin (n + 3) :=
  ![i, cyclicNext i, cyclicPrev i]

theorem cyclicCollarFrameIndex_injective {n : ℕ} (i : Fin (n + 3)) :
    Injective (cyclicCollarFrameIndex i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp_all [cyclicCollarFrameIndex, cyclicNext_ne i, cyclicPrev_ne i, cyclicNext_ne_prev i,
      (cyclicNext_ne i).symm, (cyclicPrev_ne i).symm, (cyclicNext_ne_prev i).symm]

/-- Standard frame points in order: infinity, minus one, plus one. -/
def cyclicCollarReference : Fin 3 → ℂ := ![1, realBoundaryPoint (-1), realBoundaryPoint 1]

/-- The actual gauge placing a mark at infinity and its neighbours at `-1,1`. -/
def cyclicCollarGauge {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : DiscAutomorphism :=
  (StableExtraction.rotationDisc (d.puncture i) (mark_norm d i)).symm.trans (cyclicCollarAffine d i).gauge

/-- The Cayley coordinate whose pole is the marked point. -/
def cyclicCollarCoordinate {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) (z : ℂ) : ℂ :=
  ((cyclicCollarAffine d i).scale : ℂ) * centeredCayley (d.puncture i) z + (cyclicCollarAffine d i).offset

private theorem finiteMark_rotate_eq {n : ℕ} (d : PolygonDomain (n + 2)) {i j : Fin (n + 3)} (h : j ≠ i) :
    (d.puncture i)⁻¹ * d.puncture j = realBoundaryPoint (finiteMark d i j) := by
  rw [rotate_puncture]
  exact phase_eq_cayley (angleFrom_mem d h)

private theorem cyclicCollarCoordinate_puncture_eq {n : ℕ} (d : PolygonDomain (n + 2))
    {i j : Fin (n + 3)} (h : j ≠ i) :
    cyclicCollarCoordinate d i (d.puncture j) = ((cyclicCollarAffine d i).apply (finiteMark d i j) : ℂ) := by
  unfold cyclicCollarCoordinate BoundaryAffine.apply
  rw [centeredCayley_eq (mark_ne_zero d i), finiteMark_rotate_eq d h]
  change ((cyclicCollarAffine d i).scale : ℂ) * inverseCayley (cayley (finiteMark d i j : ℂ)) + _ = _
  rw [inverseCayley_cayley (by simp), ofReal_add, ofReal_mul]

theorem cyclicCollarCoordinate_puncture_norm_le {n : ℕ} (d : PolygonDomain (n + 2))
    {i j : Fin (n + 3)} (h : j ≠ i) : ‖cyclicCollarCoordinate d i (d.puncture j)‖ ≤ 1 := by
  rw [cyclicCollarCoordinate_puncture_eq d h, norm_real, Real.norm_eq_abs]
  exact abs_le.mpr (cyclicCollarAffine_mark_mem d h)

theorem cyclicCollarGauge_marks {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) (k : Fin 3) :
    (cyclicCollarGauge d i).toFun (d.puncture (cyclicCollarFrameIndex i k)) = cyclicCollarReference k := by
  fin_cases k
  · change (cyclicCollarAffine d i).gauge.toFun ((d.puncture i)⁻¹ * d.puncture i) = 1
    rw [inv_mul_cancel₀ (mark_ne_zero d i), BoundaryAffine.gauge_one]
  · change (cyclicCollarAffine d i).gauge.toFun ((d.puncture i)⁻¹ * d.puncture (cyclicNext i)) =
      realBoundaryPoint (-1)
    rw [finiteMark_rotate_eq d (cyclicNext_ne i), BoundaryAffine.gauge_real, cyclicCollarAffine_next]
  · change (cyclicCollarAffine d i).gauge.toFun ((d.puncture i)⁻¹ * d.puncture (cyclicPrev i)) =
      realBoundaryPoint 1
    rw [finiteMark_rotate_eq d (cyclicPrev_ne i), BoundaryAffine.gauge_real, cyclicCollarAffine_prev]

theorem cyclicCollarGauge_inv_marks {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) (k : Fin 3) :
    (cyclicCollarGauge d i).invFun (cyclicCollarReference k) = d.puncture (cyclicCollarFrameIndex i k) := by
  rw [← cyclicCollarGauge_marks d i k, (cyclicCollarGauge d i).inverse.1
    (sphere_subset_closedBall (d.puncture_mem_discBoundary _))]

theorem cyclicCollarGauge_coordinate {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) {z : ℂ}
    (hz : z ∈ closedDisc) (hi : z ≠ d.puncture i) :
    let w := (cyclicCollarGauge d i).toFun z
    I * (1 + w) / (1 - w) = cyclicCollarCoordinate d i z := by
  let r := StableExtraction.rotationDisc (d.puncture i) (mark_norm d i)
  let v := r.invFun z
  let f := cyclicCollarAffine d i
  have hv : v ∈ closedDisc := r.mapsTo_closed_inv hz
  have hv1 : v ≠ 1 := by
    intro he
    have h := r.inverse.2 hz
    change d.puncture i * v = z at h
    rw [he, mul_one] at h
    exact hi h.symm
  have hIm := inverseCayley_im_nonneg hv hv1
  have hIm' : 0 ≤ ((f.scale : ℂ) * inverseCayley v + f.offset).im := by
    simpa only [add_im, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero] using mul_nonneg f.scale_pos.le hIm
  have heq : f.gauge.toFun v = cayley ((f.scale : ℂ) * inverseCayley v + f.offset) := by
    have h := f.gauge_cayley hIm
    rwa [cayley_inverseCayley hv1] at h
  change inverseCayley (f.gauge.toFun v) = cyclicCollarCoordinate d i z
  rw [heq, inverseCayley_cayley hIm', cyclicCollarCoordinate, centeredCayley_eq (mark_ne_zero d i)]
  rfl

private theorem centeredCayley_sub (p z w : ℂ) (hz : z ≠ p) (hw : w ≠ p) :
    centeredCayley p z - centeredCayley p w = (2 * I * p) * (z - w) / ((p - z) * (p - w)) := by
  unfold centeredCayley
  field_simp [sub_ne_zero.mpr hz.symm, sub_ne_zero.mpr hw.symm]
  ring

private theorem centeredCayley_pair (p q z : ℂ) (hpq : p ≠ q) (hzp : z ≠ p) (hzq : z ≠ q) :
    (centeredCayley p z - centeredCayley p q) * (centeredCayley q z - centeredCayley q p) =
      (2 * I * p) * (2 * I * q) / ((p - q) * (q - p)) := by
  rw [centeredCayley_sub p z q hzp hpq.symm, centeredCayley_sub q z p hzq hpq]
  field_simp [sub_ne_zero.mpr hpq, sub_ne_zero.mpr hpq.symm,
    sub_ne_zero.mpr hzp.symm, sub_ne_zero.mpr hzq.symm]
  ring

private theorem cyclicCollarCoordinate_pair {n : ℕ} (d : PolygonDomain (n + 2))
    {i j : Fin (n + 3)} (hij : i ≠ j) {z w : ℂ}
    (hzi : z ≠ d.puncture i) (hzj : z ≠ d.puncture j)
    (hwi : w ≠ d.puncture i) (hwj : w ≠ d.puncture j) :
    (cyclicCollarCoordinate d i z - cyclicCollarCoordinate d i (d.puncture j)) *
        (cyclicCollarCoordinate d j z - cyclicCollarCoordinate d j (d.puncture i)) =
      (cyclicCollarCoordinate d i w - cyclicCollarCoordinate d i (d.puncture j)) *
        (cyclicCollarCoordinate d j w - cyclicCollarCoordinate d j (d.puncture i)) := by
  have hs (a : Fin (n + 3)) (x y : ℂ) : cyclicCollarCoordinate d a x - cyclicCollarCoordinate d a y =
      ((cyclicCollarAffine d a).scale : ℂ) * (centeredCayley (d.puncture a) x - centeredCayley (d.puncture a) y) := by
    unfold cyclicCollarCoordinate
    ring
  have hpq := (V4.polygonDomain_puncture_injective d).ne hij
  simp only [hs, mul_mul_mul_comm ((cyclicCollarAffine d i).scale : ℂ) _
    ((cyclicCollarAffine d j).scale : ℂ), centeredCayley_pair _ _ _ hpq hzi hzj,
    centeredCayley_pair _ _ _ hpq hwi hwj]

/-- The closed deep collar in the punctured half-plane coordinate at a mark. -/
def cyclicCollarRegion {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : Set ℂ :=
  {z | z ∈ closedDisc ∧ z ≠ d.puncture i ∧ 4 ≤ ‖cyclicCollarCoordinate d i z‖}

theorem cyclicCollarRegion_subset_surface {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    cyclicCollarRegion d i ⊆ d.surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨j, rfl⟩
  by_cases h : j = i
  · exact hz.2.1 (congrArg d.puncture h)
  · linarith [hz.2.2, cyclicCollarCoordinate_puncture_norm_le d h]

/-- The same deep end cutoff works for all stable arities and representatives. -/
theorem cyclicCollarRegion_separated {n : ℕ} (d : PolygonDomain (n + 2)) :
    Pairwise fun i j ↦ Disjoint (cyclicCollarRegion d i) (cyclicCollarRegion d j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_cases h : cyclicNext i = j
    · exact ⟨cyclicPrev i, cyclicPrev_ne i, h ▸ (cyclicNext_ne_prev i).symm⟩
    · exact ⟨cyclicNext i, cyclicNext_ne i, h⟩
  let A (w : ℂ) := cyclicCollarCoordinate d i w - cyclicCollarCoordinate d i (d.puncture j)
  let B (w : ℂ) := cyclicCollarCoordinate d j w - cyclicCollarCoordinate d j (d.puncture i)
  have hA : 3 ≤ ‖A z‖ := by
    have he := norm_add_le (A z) (cyclicCollarCoordinate d i (d.puncture j))
    rw [show A z + cyclicCollarCoordinate d i (d.puncture j) = cyclicCollarCoordinate d i z from sub_add_cancel _ _] at he
    linarith [hzi.2.2, cyclicCollarCoordinate_puncture_norm_le d hij.symm]
  have hB : 3 ≤ ‖B z‖ := by
    have he := norm_add_le (B z) (cyclicCollarCoordinate d j (d.puncture i))
    rw [show B z + cyclicCollarCoordinate d j (d.puncture i) = cyclicCollarCoordinate d j z from sub_add_cancel _ _] at he
    linarith [hzj.2.2, cyclicCollarCoordinate_puncture_norm_le d hij]
  have hA' : ‖A (d.puncture k)‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith [cyclicCollarCoordinate_puncture_norm_le d hki,
      cyclicCollarCoordinate_puncture_norm_le d hij.symm])
  have hB' : ‖B (d.puncture k)‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith [cyclicCollarCoordinate_puncture_norm_le d hkj,
      cyclicCollarCoordinate_puncture_norm_le d hij])
  have hinj := V4.polygonDomain_puncture_injective d
  have he : A z * B z = A (d.puncture k) * B (d.puncture k) :=
    cyclicCollarCoordinate_pair d hij hzi.2.1 hzj.2.1 (hinj.ne hki) (hinj.ne hkj)
  have hnorm := congrArg norm he
  simp only [norm_mul] at hnorm
  have hlo := mul_le_mul hA hB (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg (A z))
  have hhi := mul_le_mul hA' hB' (norm_nonneg (B (d.puncture k))) (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end JainFirst.NativeInterface.V2
