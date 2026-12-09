module

public import JainFirst.Floer.RoundDiscProductEquatorPhysical
public import JainFirst.Floer.RoundDiscProductTrineEquatorTrace
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorTrace
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Lift the actual round factor's marked evaluation to the native smooth
unit circle, not merely to the affine real boundary line. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

private theorem cayley_inverse_mem_circle (a : Circle) (s : ℝ) :
    (a : ℂ) * (I - (s : ℂ)) / ((s : ℂ) + I) ∈ sphere (0 : ℂ) 1 := by
  have hn : (s : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have he : ‖(a : ℂ) * (I - (s : ℂ)) / ((s : ℂ) + I)‖ = ‖((s : ℂ) - I) / ((s : ℂ) + I)‖ := by
    simp only [norm_div, norm_mul, Circle.norm_coe, one_mul, norm_sub_rev (a := I) (b := (s : ℂ))]
  rw [mem_sphere_zero_iff_norm, he]
  exact le_antisymm ((norm_sub_I_div_add_I_le_one_iff hn).2 (by simp))
    (le_of_not_gt (fun h ↦ False.elim (by simpa using (norm_sub_I_div_add_I_lt_one_iff hn).1 h)))

/-- The actual smooth circle-valued lift of the inverse real Cayley coordinate. -/
def roundDiscEquatorCircleCurve (a : Circle) (s : ℝ) : Circle :=
  ⟨(a : ℂ) * (I - (s : ℂ)) / ((s : ℂ) + I), cayley_inverse_mem_circle a s⟩

@[simp] theorem roundDiscEquatorCircleCurve_zero (a : Circle) : roundDiscEquatorCircleCurve a 0 = a := by
  apply Subtype.ext
  change (a : ℂ) * (I - (0 : ℂ)) / ((0 : ℂ) + I) = a
  simp [I_ne_zero]

/-- The lifted curve is smooth for the actual native one-sphere structure. -/
theorem contMDiff_roundDiscEquatorCircleCurve (a : Circle) :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (roundDiscEquatorCircleCurve a) := by
  let f (z : ℂ) := (a : ℂ) * (I - z) / (z + I)
  have h : ContDiff ℝ ∞ (f ∘ Complex.ofReal) := contDiff_iff_contDiffAt.2 fun s ↦
    ((contDiffAt_mul_I_sub_div_add_I (n := ∞) (a : ℂ)
      (add_I_ne_zero_of_im_nonneg (by simp : 0 ≤ ((s : ℂ)).im))).restrict_scalars ℝ).comp s
      Complex.ofRealCLM.contDiff.contDiffAt
  exact h.contMDiff.codRestrict_sphere (cayley_inverse_mem_circle a)

/-- The physical value of the lift is the exact original inverse Cayley chart. -/
theorem roundDiscEquatorCircleCurve_embed (a : Circle) (s : ℝ) :
    (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve a s)).val = (roundDiscEquatorRealPoint a s).val := by
  change TiltedTorus.sphereCoordinates (((a : ℂ) * (I - (s : ℂ)) / ((s : ℂ) + I) : ℂ) : OnePoint ℂ) =
    (roundDiscEquatorCoordinate a).symm (s : ℂ)
  rw [roundDiscEquatorCoordinate_symm_apply]

/-- The actual smooth real readout near the selected mark on the circle. -/
def roundDiscEquatorCircleRead (a x : Circle) : ℝ := (roundDiscEquatorCayley a (x : ℂ)).re

private theorem circleRead_curve (a : Circle) :
    roundDiscEquatorCircleRead a ∘ roundDiscEquatorCircleCurve a = id := by
  funext s
  have h : (s : ℂ) ∈ (roundDiscEquatorCayley a).target := add_I_ne_zero_of_im_nonneg (by simp)
  exact (congrArg Complex.re ((roundDiscEquatorCayley a).right_inv h)).trans (Complex.ofReal_re s)

private theorem contMDiffAt_circleRead (a : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (roundDiscEquatorCircleRead a) a := by
  have hn : (a : ℂ) + a ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero a)
  have h := (contDiffAt_I_mul_sub_div_add (n := ∞) (a : ℂ) hn).restrict_scalars ℝ
  have hh := Complex.reCLM.contDiff.contDiffAt.comp (a : ℂ) h
  exact hh.contMDiffAt.comp a (contMDiff_coe_sphere (n := 1) a)

/-- The genuine smooth lift has invertible differential at its centre, before
any arbitrary choice of a native manifold coordinate at that point. -/
theorem exists_roundDiscEquatorCircleCurve_derivative (a : Circle) :
    ∃ B : TangentSpace 𝓘(ℝ) (0 : ℝ) ≃L[ℝ] TangentSpace (𝓡 1) (roundDiscEquatorCircleCurve a 0),
      HasMFDerivAt 𝓘(ℝ) (𝓡 1) (roundDiscEquatorCircleCurve a) 0 B.toContinuousLinearMap := by
  let c := roundDiscEquatorCircleCurve a
  let k := roundDiscEquatorCircleRead a
  let A := mfderiv 𝓘(ℝ) (𝓡 1) c 0
  let L := mfderiv (𝓡 1) 𝓘(ℝ) k (c 0)
  have hc := ((contMDiff_roundDiscEquatorCircleCurve a) 0).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt (𝓡 1) 𝓘(ℝ) k (c 0) := by
    change MDifferentiableAt (𝓡 1) 𝓘(ℝ) k (roundDiscEquatorCircleCurve a 0)
    rw [roundDiscEquatorCircleCurve_zero]
    exact (contMDiffAt_circleRead a).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp 0 hk hc
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (roundDiscEquatorCircleRead a ∘ roundDiscEquatorCircleCurve a) 0 = L.comp A at hcomp
  rw [circleRead_curve a, mfderiv_id] at hcomp
  have hh : LeftInverse L A := fun s ↦ (DFunLike.congr_fun hcomp s).symm
  have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ)) = Module.finrank ℝ (TangentSpace (𝓡 1) (c 0)) := by
    change Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
    simp
  have hs : Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hrank).1 hh.injective
  let B := (LinearEquiv.ofBijective A.toLinearMap ⟨hh.injective, hs⟩).toContinuousLinearEquiv
  exact ⟨B, hc.hasMFDerivAt⟩

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The lifted native first-mark evaluation is literally the true physical
boundary value in the circle brane. -/
theorem roundDiscEquatorNativeMarkedRead_lift (hq : 2 < q) (a : Circle)
    (x : RoundDiscEquatorNativeGraph (q := q)) :
    (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve a (roundDiscEquatorNativeMarkedRead hq x))).val =
      roundDiscEquatorNativeMap hq a x 1 := by
  rw [roundDiscEquatorCircleCurve_embed]
  have h := (roundDiscEquatorNativeMap_real_boundary hq a x (1 : Circle)).symm
  exact h

end JainFirst.NativeInterface.V2
