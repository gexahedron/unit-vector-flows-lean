module

public import JainFirst.Floer.RoundDiscProductConstantEquator
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Diffeomorph
import all JainFirst.Floer.RoundDiscProductConstantEquator
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Centered conformal coordinates for the genuine constant round factor

The actual round sphere is read in its specified oriented stereographic
coordinate and then a Cayley coordinate sends the equator to the real
axis. This is a true physical chart, not only an abstract boundary line.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 135000

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "S" => TiltedTorus.sphereCoordinates

/-- The rotated Cayley coordinate on the two actual affine domains. -/
def roundDiscEquatorCayley (a : Circle) : PartialDiffeomorph Iℝ Iℝ ℂ ℂ ∞ where
  toFun z := I * ((a : ℂ) - z) / (a + z)
  invFun w := (a : ℂ) * (I - w) / (w + I)
  source := {z | (a : ℂ) + z ≠ 0}
  target := {w | w + I ≠ 0}
  map_source' := by
    intro z hz
    change (a : ℂ) + z ≠ 0 at hz
    change I * ((a : ℂ) - z) / (a + z) + I ≠ 0
    have h : I * ((a : ℂ) - z) / (a + z) + I = 2 * I * a / (a + z) := by
      field_simp
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Circle.coe_ne_zero a)) hz
  map_target' := fun w _ ↦ by
    change (a : ℂ) + (a : ℂ) * (I - w) / (w + I) ≠ 0
    intro h
    exact mul_I_sub_div_add_I_ne_neg (Circle.coe_ne_zero a) w (by linear_combination h)
  left_inv' := fun _ hz ↦ mul_I_sub_I_mul_sub_div_add_div_add_I (Circle.coe_ne_zero a) hz
  right_inv' := fun _ hw ↦ I_mul_sub_mul_I_sub_div_add_I_div_add (Circle.coe_ne_zero a) hw
  open_source := isOpen_ne.preimage (continuous_const.add continuous_id)
  open_target := isOpen_ne.preimage (continuous_id.add continuous_const)
  contMDiffOn_toFun z hz := by
    change (a : ℂ) + z ≠ 0 at hz
    have h := (contDiffAt_I_mul_sub_div_add (n := ∞) (a : ℂ) hz).restrict_scalars ℝ
    exact h.contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun w hw := by
    change w + I ≠ 0 at hw
    have h := (contDiffAt_mul_I_sub_div_add_I (n := ∞) (a : ℂ) hw).restrict_scalars ℝ
    exact h.contMDiffAt.contMDiffWithinAt

/-- The actual, oriented finite sphere coordinate. -/
def roundDiscEquatorCoordinate (a : Circle) : PartialDiffeomorph (𝓡 2) Iℝ UnitSphere ℂ ∞ := by
  have he : OnePoint.affineChart ∈ IsManifold.maximalAtlas Iℝ ∞ (OnePoint ℂ) := by
    rw [← OnePoint.chartAt_coe (0 : ℂ)]
    exact IsManifold.chart_mem_maximalAtlas (I := Iℝ) (n := ∞) _
  let C : PartialDiffeomorph Iℝ Iℝ (OnePoint ℂ) ℂ ∞ := {
    toPartialEquiv := OnePoint.affineChart.toPartialEquiv
    open_source := OnePoint.affineChart.open_source
    open_target := OnePoint.affineChart.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  exact ((S).symm.toPartialDiffeomorph.trans C).trans (roundDiscEquatorCayley a)

theorem roundDiscEquatorCoordinate_symm_apply (a : Circle) (w : ℂ) :
    (roundDiscEquatorCoordinate a).symm w = (S) (((a : ℂ) * (I - w) / (w + I) : ℂ) : OnePoint ℂ) := by
  simp only [roundDiscEquatorCoordinate, PartialDiffeomorph.symm_toPartialEquiv,
    PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
  change (S) (OnePoint.affineChart.symm ((a : ℂ) * (I - w) / (w + I))) = _
  rw [OnePoint.affineChart_symm_apply]

@[simp] theorem roundDiscEquatorCoordinate_symm_zero (a : Circle) :
    (roundDiscEquatorCoordinate a).symm 0 = (roundDiscSphereEquatorPoint a).val := by
  rw [roundDiscEquatorCoordinate_symm_apply]
  change (S) (((a : ℂ) * (I - 0) / (0 + I) : ℂ) : OnePoint ℂ) = (S) ((a : ℂ) : OnePoint ℂ)
  simp [I_ne_zero]

theorem roundDiscEquatorCoordinate_target (a : Circle) (w : ℂ) :
    w ∈ (roundDiscEquatorCoordinate a).target ↔ w + I ≠ 0 := by
  change (w + I ≠ 0 ∧ _ ∧ _) ↔ _
  simp

private theorem coe_mem_sphereEquator_iff_norm (w : ℂ) :
    (w : OnePoint ℂ) ∈ sphereEquator ↔ ‖w‖ = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    rw [← OnePoint.coe_injective hc, Circle.norm_coe]
  · intro hn
    exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩

/-- The exact nonlinear inverse chart maps the real axis to the literal
round equator, and no other point of its coordinate domain lies there. -/
theorem roundDiscEquatorCoordinate_symm_mem_iff (a : Circle) {w : ℂ} (hw : w + I ≠ 0) :
    (roundDiscEquatorCoordinate a).symm w ∈ roundDiscSphereEquator ↔ w.im = 0 := by
  rw [roundDiscEquatorCoordinate_symm_apply, ← roundDiscSphereEquator_mem_coordinates,
    (S).symm_apply_apply, coe_mem_sphereEquator_iff_norm]
  have he : ‖(a : ℂ) * (I - w) / (w + I)‖ = ‖(w - I) / (w + I)‖ := by
    simp only [norm_div, norm_mul, Circle.norm_coe, one_mul, norm_sub_rev (a := I) (b := w)]
  rw [he]
  constructor
  · intro h
    refine le_antisymm (le_of_not_gt (fun hp ↦ (ne_of_lt ((norm_sub_I_div_add_I_lt_one_iff hw).2 hp)) h)) ?_
    exact (norm_sub_I_div_add_I_le_one_iff hw).1 h.le
  · intro h
    refine le_antisymm ((norm_sub_I_div_add_I_le_one_iff hw).2 h.ge) ?_
    exact le_of_not_gt (fun hn ↦ (ne_of_gt ((norm_sub_I_div_add_I_lt_one_iff hw).1 hn)) h)

/-- The actual inverse vertical differential is invertible, in its exact
native tangent fibre, at every chart point. -/
def roundDiscEquatorCoordinateDerivative (a : Circle) (w : ℂ) (hw : w + I ≠ 0) :
    TangentSpace Iℝ w ≃L[ℝ] TangentSpace (𝓡 2) ((roundDiscEquatorCoordinate a).symm w) :=
  (PartialDiffeomorph.isLocalDiffeomorphAt Iℝ (𝓡 2) ∞ (roundDiscEquatorCoordinate a).symm
    ((roundDiscEquatorCoordinate_target a w).2 hw)).mfderivToContinuousLinearEquiv (by simp)

theorem hasMFDerivAt_roundDiscEquatorCoordinate_symm (a : Circle) (w : ℂ) (hw : w + I ≠ 0) :
    HasMFDerivAt Iℝ (𝓡 2) (roundDiscEquatorCoordinate a).symm w
      (roundDiscEquatorCoordinateDerivative a w hw).toContinuousLinearMap := by
  exact ((roundDiscEquatorCoordinate a).symm.mdifferentiableAt (by simp)
    ((roundDiscEquatorCoordinate_target a w).2 hw)).hasMFDerivAt

/-- The differential is complex linear for the prescribed round complex
structure and the standard complex structure on the coordinate plane. -/
theorem isPseudoholomorphicAt_roundDiscEquatorCoordinate_symm (a : Circle) (w : ℂ) (hw : w + I ≠ 0) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) Jₑ
      (roundDiscEquatorCoordinate a).symm w := by
  let k (v : ℂ) : ℂ := (a : ℂ) * (I - v) / (v + I)
  let j := SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
  have hk : MDifferentiableAt Iℂ Iℂ k w :=
    (contDiffAt_mul_I_sub_div_add_I (n := 1) (a : ℂ) hw).contMDiffAt.mdifferentiableAt (by simp)
  have hj : MDifferentiableAt Iℂ Iℂ ((↑) : ℂ → OnePoint ℂ) (k w) :=
    (OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp) _
  have hC : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) j
      (((↑) : ℂ → OnePoint ℂ) ∘ k) w :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hj.comp w hk)
  have ht : (S).trans (S).symm = Diffeomorph.refl Iℝ (OnePoint ℂ) ∞ := by
    exact Diffeomorph.ext (fun x ↦ (S).symm_apply_apply x)
  have he : SmoothAlmostComplexStructure.pullback (S) Jₑ = j := by
    rw [TiltedTorus.sphereStructure, ← SmoothAlmostComplexStructure.pullback_trans, ht,
      SmoothAlmostComplexStructure.pullback_refl]
  have hs : IsPseudoholomorphicAt j Jₑ (S) (k w : OnePoint ℂ) :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨(S).mdifferentiable (by simp) _, fun v ↦ by
      rw [← he]
      exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _⟩
  have hf : ⇑(roundDiscEquatorCoordinate a).symm = (S) ∘ ((↑) : ℂ → OnePoint ℂ) ∘ k :=
    funext (roundDiscEquatorCoordinate_symm_apply a)
  rw [hf]
  exact IsPseudoholomorphicAt.comp (u := ((↑) : ℂ → OnePoint ℂ) ∘ k) hs hC

end JainFirst.NativeInterface.V2
