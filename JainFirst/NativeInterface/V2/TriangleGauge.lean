module

public import JainFirst.NativeInterface.V2.TrianglePlumbing
import JainFirst.Floer.UnaryStripTransport
import all JainFirst.StableExtraction3Automorphisms
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
The real inverse Cayley coordinate of a boundary point of angle θ is
−cos(θ/2)/sin(θ/2). It is strictly increasing between the two copies of the
output mark. These coordinates determine the positive affine map for any
two ordered triangles.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer
open Floer.UnaryStrip

private def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem phase_add (θ η : ℝ) : phase (θ + η) = phase θ * phase η := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_sub (θ η : ℝ) : phase (θ - η) = phase θ / phase η := by
  simp only [phase, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private def cayley (z : ℂ) : ℂ := (z - I) / (z + I)

/-- The real coordinate of the circle with the point (1) removed. -/
def boundaryCayleyCoordinate (θ : ℝ) : ℝ :=
  -Real.cos (θ / 2) / Real.sin (θ / 2)

private theorem sin_half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])

/-- The inverse Cayley coordinate preserves the order of angles on a punctured
circle. This is the sign needed to make the real affine normalizer holomorphic. -/
theorem strictMonoOn_boundaryCayleyCoordinate :
    StrictMonoOn boundaryCayleyCoordinate (Ioo 0 (2 * Real.pi)) := by
  intro θ hθ η hη hlt
  have hsin := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < η / 2 - θ / 2 by linarith)
    (show η / 2 - θ / 2 < Real.pi by linarith [hθ.1, hη.2])
  rw [Real.sin_sub] at hsin
  apply (div_lt_div_iff₀ (sin_half_pos hθ) (sin_half_pos hη)).2
  nlinarith only [hsin]

private theorem phase_eq_cayley {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    phase θ = cayley (boundaryCayleyCoordinate θ : ℂ) := by
  let t := θ / 2
  have hθt : θ = t + t := by dsimp [t]; ring
  have hphase : phase θ = phase t * phase t :=
    (congrArg phase hθt).trans (phase_add t t)
  have hEuler : phase t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
    rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hplus : (1 : ℂ) + phase θ = 2 * phase t * (Real.cos t : ℂ) := by
    rw [hphase, hEuler]
    linear_combination -hnorm + (Real.sin t : ℂ) ^ 2 * Complex.I_sq
  have hminus : (1 : ℂ) - phase θ = -2 * I * phase t * (Real.sin t : ℂ) := by
    rw [hphase, hEuler]
    linear_combination -hnorm + (Real.sin t : ℂ) ^ 2 * Complex.I_sq
  have hphase_ne : phase t ≠ 0 := Complex.exp_ne_zero _
  have hsin : (Real.sin t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_half_pos hθ).ne'
  have hden : (1 : ℂ) - phase θ ≠ 0 := by
    rw [hminus]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hphase_ne) hsin
  have hcoord : I * (1 + phase θ) / (1 - phase θ) =
      (boundaryCayleyCoordinate θ : ℂ) := by
    rw [hplus, hminus, boundaryCayleyCoordinate, Complex.ofReal_div, Complex.ofReal_neg]
    change I * (2 * phase t * (Real.cos t : ℂ)) /
        (-2 * I * phase t * (Real.sin t : ℂ)) =
      -(Real.cos t : ℂ) / (Real.sin t : ℂ)
    apply (div_eq_div_iff (hminus ▸ hden) hsin).2
    ring
  have hne : phase θ ≠ 1 := fun heq ↦ hden (by rw [heq, sub_self])
  have h := (TauCeti.sub_I_div_add_I_inverse hne).2
  rw [hcoord] at h
  exact h.symm

/-- Coordinates of the two input punctures after the output is rotated to (1). -/
def triangleCayleyCoordinate (d : PolygonDomain 2) (i : Fin 3) : ℝ :=
  boundaryCayleyCoordinate (d.angle i - d.angle 0)

private theorem angle_from_output_mem (d : PolygonDomain 2) (i : Fin 3)
    (hi : i ≠ 0) : d.angle i - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
  ⟨sub_pos.mpr (d.ordered (Fin.pos_iff_ne_zero.mpr hi)),
    (sub_le_self _ (d.angle_nonneg 0)).trans_lt (d.angle_lt i)⟩

/-- The two finite inverse Cayley coordinates are distinct and ordered. -/
theorem triangleCayleyCoordinate_lt (d : PolygonDomain 2) :
    triangleCayleyCoordinate d 1 < triangleCayleyCoordinate d 2 :=
  strictMonoOn_boundaryCayleyCoordinate
    (angle_from_output_mem d 1 (by decide)) (angle_from_output_mem d 2 (by decide))
    (sub_lt_sub_right (d.ordered (by decide : (1 : Fin 3) < 2)) _)

private theorem puncture_div_output_eq_cayley (d : PolygonDomain 2) (i : Fin 3)
    (hi : i ≠ 0) :
    d.puncture i / d.puncture 0 = cayley (triangleCayleyCoordinate d i : ℂ) := by
  change phase (d.angle i) / phase (d.angle 0) = _
  rw [← phase_sub]
  exact phase_eq_cayley (angle_from_output_mem d i hi)

private def triangleGaugeScale (d e : PolygonDomain 2) : ℝ :=
  (triangleCayleyCoordinate e 2 - triangleCayleyCoordinate e 1) /
    (triangleCayleyCoordinate d 2 - triangleCayleyCoordinate d 1)

private theorem triangleGaugeScale_pos (d e : PolygonDomain 2) :
    0 < triangleGaugeScale d e :=
  div_pos (sub_pos.mpr (triangleCayleyCoordinate_lt e))
    (sub_pos.mpr (triangleCayleyCoordinate_lt d))

private def triangleGaugeShift (d e : PolygonDomain 2) : ℝ :=
  triangleCayleyCoordinate e 1 - triangleGaugeScale d e * triangleCayleyCoordinate d 1

private theorem triangleGauge_apply_coordinate (d e : PolygonDomain 2) (i : Fin 3)
    (hi : i ≠ 0) :
    triangleGaugeScale d e * triangleCayleyCoordinate d i + triangleGaugeShift d e =
      triangleCayleyCoordinate e i := by
  fin_cases i
  · exact (hi rfl).elim
  · change triangleGaugeScale d e * triangleCayleyCoordinate d 1 + triangleGaugeShift d e =
      triangleCayleyCoordinate e 1
    unfold triangleGaugeShift
    ring
  · change triangleGaugeScale d e * triangleCayleyCoordinate d 2 + triangleGaugeShift d e =
      triangleCayleyCoordinate e 2
    have h : triangleGaugeScale d e *
        (triangleCayleyCoordinate d 2 - triangleCayleyCoordinate d 1) =
        triangleCayleyCoordinate e 2 - triangleCayleyCoordinate e 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (triangleCayleyCoordinate_lt d).ne')
    unfold triangleGaugeShift
    linear_combination h

private def scaleDisc (a : ℝ) (ha : 0 < a) : DiscAutomorphism :=
  StableExtraction.discRescalingAutomorphism (-1) a (by simp) ha

private theorem scaleDisc_one (a : ℝ) (ha : 0 < a) : (scaleDisc a ha).toFun 1 = 1 := by
  have hlt : ‖(((1 - a) / (1 + a) : ℝ) : ℂ)‖ < 1 :=
    StableExtraction.norm_rescalingCentre_lt_one ha
  have hden : (1 : ℂ) - (((1 - a) / (1 + a) : ℝ) : ℂ) ≠ 0 := by
    intro heq
    rw [← sub_eq_zero.mp heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  simp only [scaleDisc, StableExtraction.discRescalingAutomorphism_apply,
    neg_one_mul, neg_sub, mul_one, div_self hden]

private theorem scaleDisc_eq_cayley (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : z ≠ 1) :
    (scaleDisc a ha).toFun z = cayley ((a : ℂ) * (I * (1 + z) / (1 - z))) := by
  simpa only [scaleDisc, cayley, StableExtraction.halfPlaneRescale, neg_one_mul, neg_sub] using
    StableExtraction.discRescalingAutomorphism_eq_halfPlaneRescale (-1) a (by simp) ha hz

private theorem scaleDisc_cayley_real (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (scaleDisc a ha).toFun (cayley (x : ℂ)) = cayley ((a * x : ℝ) : ℂ) := by
  have hIm : 0 ≤ ((x : ℝ) : ℂ).im := by simp
  have hImage := bijOn_sub_I_div_add_I_im_nonneg.mapsTo hIm
  have hne : cayley (x : ℂ) ≠ 1 := fun h ↦ hImage.2 (Set.mem_singleton_iff.mpr h)
  rw [scaleDisc_eq_cayley a ha hne, show
    I * (1 + cayley (x : ℂ)) / (1 - cayley (x : ℂ)) = (x : ℂ) from
      I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hIm),
    Complex.ofReal_mul]

private theorem norm_puncture (d : PolygonDomain 2) (i : Fin 3) :
    ‖d.puncture i‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary i)

private theorem puncture_ne_zero (d : PolygonDomain 2) (i : Fin 3) : d.puncture i ≠ 0 :=
  norm_pos_iff.mp (norm_puncture d i ▸ one_pos)

private theorem translateDisc_cayley_real (b x : ℝ) :
    (translateDisc b).toFun (cayley (x : ℂ)) = cayley ((x + b : ℝ) : ℂ) := by
  simpa only [cayley, Complex.ofReal_add] using
    translateDisc_cayley b (show 0 ≤ ((x : ℝ) : ℂ).im by simp)

/-- The actual biholomorphism taking all three ordered boundary points of one
triangle to another. The dilation is positive because both angle orders agree. -/
def triangleGauge (d e : PolygonDomain 2) : DiscAutomorphism :=
  ((StableExtraction.rotationDisc (d.puncture 0) (norm_puncture d 0)).symm.trans
    (scaleDisc (triangleGaugeScale d e) (triangleGaugeScale_pos d e))).trans
    ((translateDisc (triangleGaugeShift d e)).trans
      (StableExtraction.rotationDisc (e.puncture 0) (norm_puncture e 0)))

theorem triangleGauge_puncture (d e : PolygonDomain 2) (i : Fin 3) :
    (triangleGauge d e).toFun (d.puncture i) = e.puncture i := by
  simp only [triangleGauge, DiscAutomorphism.trans, DiscAutomorphism.symm,
    StableExtraction.rotationDisc, Function.comp_apply]
  by_cases hi : i = 0
  · subst i
    rw [inv_mul_cancel₀ (puncture_ne_zero d 0), scaleDisc_one, translateDisc_one, mul_one]
  · rw [show (d.puncture 0)⁻¹ * d.puncture i = d.puncture i / d.puncture 0 by
        rw [div_eq_mul_inv, mul_comm],
      puncture_div_output_eq_cayley d i hi,
      scaleDisc_cayley_real, translateDisc_cayley_real, triangleGauge_apply_coordinate d e i hi,
      ← puncture_div_output_eq_cayley e i hi, ← mul_div_assoc,
      mul_comm (e.puncture 0), mul_div_cancel_right₀ _ (puncture_ne_zero e 0)]

/-- Normalize any ordered triangle to the actual fixed V2 triangle. -/
def triangleNormalizer (d : PolygonDomain 2) : DiscAutomorphism :=
  triangleGauge d NativeInterface.V2.normalizedTriangle

theorem triangleNormalizer_puncture (d : PolygonDomain 2) (i : Fin 3) :
    (triangleNormalizer d).toFun (d.puncture i) =
      NativeInterface.V2.normalizedTriangle.puncture i :=
  triangleGauge_puncture d NativeInterface.V2.normalizedTriangle i

theorem triangleNormalizer_inv_puncture (d : PolygonDomain 2) (i : Fin 3) :
    (triangleNormalizer d).invFun (NativeInterface.V2.normalizedTriangle.puncture i) =
      d.puncture i := by
  rw [← triangleNormalizer_puncture d i,
    (triangleNormalizer d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i))]


end JainFirst.NativeInterface.V2
