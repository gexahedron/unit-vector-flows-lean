module

public import JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.TriangleGauge
import JainFirst.Floer.UnaryStripTransport
import all JainFirst.StableExtraction3Automorphisms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
Normalize a stable marked disc by its output, first input and last input.
The positive affine map in the punctured boundary coordinate determines the
remaining angles in their original index order.
-/

open Complex Function Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- The angle in `(0, 2π)` of a real boundary Cayley coordinate. -/
def boundaryCayleyAngle (x : ℝ) : ℝ := 2 * (Real.arctan x + Real.pi / 2)

theorem boundaryCayleyAngle_mem (x : ℝ) : boundaryCayleyAngle x ∈ Ioo 0 (2 * Real.pi) := by
  constructor
  · unfold boundaryCayleyAngle
    linarith [Real.neg_pi_div_two_lt_arctan x]
  · unfold boundaryCayleyAngle
    linarith [Real.arctan_lt_pi_div_two x]

theorem strictMono_boundaryCayleyAngle : StrictMono boundaryCayleyAngle := by
  intro x y hxy
  unfold boundaryCayleyAngle
  linarith [Real.arctan_strictMono hxy]

theorem boundaryCayleyCoordinate_angle (x : ℝ) :
    boundaryCayleyCoordinate (boundaryCayleyAngle x) = x := by
  unfold boundaryCayleyCoordinate
  rw [show boundaryCayleyAngle x / 2 = Real.arctan x + Real.pi / 2 by
    unfold boundaryCayleyAngle
    ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

theorem boundaryCayleyAngle_coordinate {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    boundaryCayleyAngle (boundaryCayleyCoordinate θ) = θ := by
  apply strictMonoOn_boundaryCayleyCoordinate.injOn (boundaryCayleyAngle_mem _) hθ
  exact boundaryCayleyCoordinate_angle _

private def firstInput {n : ℕ} (hn : 2 ≤ n) : Fin (n + 1) := ⟨1, by omega⟩

private def frameIndex {n : ℕ} (hn : 2 ≤ n) : Fin 3 → Fin (n + 1) :=
  ![0, firstInput hn, Fin.last n]

private theorem frameIndex_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (frameIndex hn) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [frameIndex, firstInput, Fin.lt_def] <;> omega

private def frameTriangle {n : ℕ} (hn : 2 ≤ n) (d : Domain n) : Domain 2 where
  angle i := d.angle (frameIndex hn i)
  angle_nonneg i := d.angle_nonneg (frameIndex hn i)
  angle_lt i := d.angle_lt (frameIndex hn i)
  ordered := d.ordered.comp (frameIndex_strictMono hn)

/-- The actual disc automorphism fixing the three reference angles of a stable
marked polygon. -/
def stableNormalizer {n : ℕ} (hn : 2 ≤ n) (d : Domain n) : DiscAutomorphism :=
  triangleNormalizer (frameTriangle hn d)

private theorem angleDifference_mem {n : ℕ} (d : Domain n) (i : Fin (n + 1))
    (hi : i ≠ 0) : d.angle i - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
  ⟨sub_pos.mpr (d.ordered (Fin.pos_iff_ne_zero.mpr hi)),
    (sub_le_self _ (d.angle_nonneg 0)).trans_lt (d.angle_lt i)⟩

private def sourceCoordinate {n : ℕ} (d : Domain n) (i : Fin (n + 1)) : ℝ :=
  boundaryCayleyCoordinate (d.angle i - d.angle 0)

private theorem sourceCoordinate_lt {n : ℕ} (d : Domain n) {i j : Fin (n + 1)}
    (hi : i ≠ 0) (hij : i < j) : sourceCoordinate d i < sourceCoordinate d j :=
  strictMonoOn_boundaryCayleyCoordinate (angleDifference_mem d i hi)
    (angleDifference_mem d j (Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr hi).trans hij)))
    (sub_lt_sub_right (d.ordered hij) _)

private def normalizedCoordinate {n : ℕ} (hn : 2 ≤ n) (d : Domain n)
    (i : Fin (n + 1)) : ℝ :=
  triangleGaugeScale (frameTriangle hn d) normalizedTriangle * sourceCoordinate d i +
    triangleGaugeShift (frameTriangle hn d) normalizedTriangle

private theorem normalizedCoordinate_frame {n : ℕ} (hn : 2 ≤ n) (d : Domain n)
    (i : Fin 3) (hi : i ≠ 0) :
    normalizedCoordinate hn d (frameIndex hn i) = triangleCayleyCoordinate normalizedTriangle i :=
  triangleGauge_apply_coordinate (frameTriangle hn d) normalizedTriangle i hi

private def normalizedAngle {n : ℕ} (hn : 2 ≤ n) (d : Domain n) (i : Fin (n + 1)) : ℝ :=
  if i = 0 then 0 else boundaryCayleyAngle (normalizedCoordinate hn d i)

private theorem normalizedAngle_frame {n : ℕ} (hn : 2 ≤ n) (d : Domain n)
    (i : Fin 3) (hi : i ≠ 0) :
    normalizedAngle hn d (frameIndex hn i) = normalizedTriangle.angle i := by
  have hne : frameIndex hn i ≠ 0 := (frameIndex_strictMono hn).injective.ne hi
  rw [normalizedAngle, ite_eq_right hne, normalizedCoordinate_frame hn d i hi,
    triangleCayleyCoordinate, normalizedTriangle_mem.1, sub_zero]
  apply boundaryCayleyAngle_coordinate
  refine ⟨?_, normalizedTriangle.angle_lt i⟩
  simpa only [normalizedTriangle_mem.1] using
    normalizedTriangle.ordered (Fin.pos_iff_ne_zero.mpr hi)

private theorem normalizedAngle_pos {n : ℕ} (hn : 2 ≤ n) (d : Domain n) {i : Fin (n + 1)}
    (hi : i ≠ 0) : 0 < normalizedAngle hn d i := by
  rw [normalizedAngle, ite_eq_right hi]
  exact (boundaryCayleyAngle_mem _).1

/-- The normalized domain retains every labelled input of the original polygon. -/
def stableNormalizedDomain {n : ℕ} (hn : 2 ≤ n) (d : Domain n) : NormalizedDomain n := by
  let e : Domain n :=
    { angle := normalizedAngle hn d
      angle_nonneg := by
        intro i
        by_cases hi : i = 0
        · simp [normalizedAngle, hi]
        · exact (normalizedAngle_pos hn d hi).le
      angle_lt := by
        intro i
        by_cases hi : i = 0
        · simpa [normalizedAngle, hi] using mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos
        · rw [normalizedAngle, ite_eq_right hi]
          exact (boundaryCayleyAngle_mem _).2
      ordered := by
        intro i j hij
        have hj : j ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le i) hij)
        by_cases hi : i = 0
        · rw [hi, normalizedAngle, ite_eq_left rfl]
          exact normalizedAngle_pos hn d hj
        · rw [normalizedAngle, ite_eq_right hi, normalizedAngle, ite_eq_right hj]
          apply strictMono_boundaryCayleyAngle
          exact add_lt_add_left
            (mul_lt_mul_of_pos_left (sourceCoordinate_lt d hi hij)
              (triangleGaugeScale_pos (frameTriangle hn d) normalizedTriangle)) _ }
  refine ⟨e, ?_, ?_, ?_⟩
  · change normalizedAngle hn d 0 = 0
    simp [normalizedAngle]
  · change normalizedAngle hn d (frameIndex hn 2) = _
    exact (normalizedAngle_frame hn d 2 (by decide)).trans normalizedTriangle_mem.2.1
  · intro i hi
    have h : i = firstInput hn := Fin.ext hi
    subst i
    change normalizedAngle hn d (frameIndex hn 1) = _
    exact (normalizedAngle_frame hn d 1 (by decide)).trans (normalizedTriangle_mem.2.2 1 rfl)

/-- Normalization sends every marked point to its corresponding marked point. -/
theorem stableNormalizer_puncture {n : ℕ} (hn : 2 ≤ n) (d : Domain n) (i : Fin (n + 1)) :
    (stableNormalizer hn d).toFun (d.puncture i) = (stableNormalizedDomain hn d).val.puncture i := by
  have hOutput : d.puncture 0 = (frameTriangle hn d).puncture 0 := rfl
  have hOne : normalizedTriangle.puncture 0 = 1 := by
    simp [PolygonDomain.puncture, normalizedTriangle_mem.1]
  by_cases hi : i = 0
  · subst i
    rw [hOutput]
    change (triangleNormalizer (frameTriangle hn d)).toFun ((frameTriangle hn d).puncture 0) =
      phase (normalizedAngle hn d 0)
    rw [triangleNormalizer_puncture, hOne]
    simp [normalizedAngle, phase]
  · have hphase : d.puncture i / d.puncture 0 = cayley (sourceCoordinate d i : ℂ) := by
      change phase (d.angle i) / phase (d.angle 0) = _
      rw [← phase_sub]
      exact phase_eq_cayley (angleDifference_mem d i hi)
    change (triangleGauge (frameTriangle hn d) normalizedTriangle).toFun (d.puncture i) =
      phase (normalizedAngle hn d i)
    simp only [triangleGauge, DiscAutomorphism.trans, DiscAutomorphism.symm,
      StableExtraction.rotationDisc, Function.comp_apply]
    rw [hOne, one_mul, ← hOutput, mul_comm ((d.puncture 0)⁻¹), ← div_eq_mul_inv,
      hphase, scaleDisc_cayley_real, translateDisc_cayley_real, normalizedAngle, ite_eq_right hi]
    change cayley (normalizedCoordinate hn d i : ℂ) =
      phase (boundaryCayleyAngle (normalizedCoordinate hn d i))
    rw [phase_eq_cayley (boundaryCayleyAngle_mem _), boundaryCayleyCoordinate_angle]

/-- The inverse normalizing automorphism recovers the original marked points. -/
theorem stableNormalizer_inv_puncture {n : ℕ} (hn : 2 ≤ n) (d : Domain n) (i : Fin (n + 1)) :
    (stableNormalizer hn d).invFun ((stableNormalizedDomain hn d).val.puncture i) = d.puncture i := by
  rw [← stableNormalizer_puncture hn d i,
    (stableNormalizer hn d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i))]


end JainFirst.NativeInterface.V2
