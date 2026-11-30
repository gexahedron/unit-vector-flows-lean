module

public import JainFirst.Native.BlockC2SphereDegree
public import JainFirst.Native.BlockC2ProductChern
public import JainFirst.Native.BlockCSpheres
import all JainFirst.Native.BlockC2SphereDegree
import all JainFirst.Native.BlockC2ProductChern
import all JainFirst.Native.BlockC2SphereChern
import all JainFirst.J0TriangleSphereArea
import all JainFirst.SphereProductMaslovSections

/-!
# Actual block sphere area and the frozen Chern convention

The same pushed-forward complex fundamental class is used for integration and
V2's product-tangent Chern pairing. The round product area is exactly two pi
times that pairing. Nonconstant native spheres consequently have Chern number
at least two. This is a component statement, not a strip index balance.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Module TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- The actual integral class of a block sphere, with the coefficient convention of V2. -/
def blockSphereClass (u : HolomorphicSphere (potentialProductStructure (Fin 3))) :
    NativeInterface.V2.IntegralChernHomology 3 :=
  (sphereChernHomologyFunctor.map
    (TopCat.ofHom (⟨u.val, u.property.1.continuous⟩ : C(OnePoint ℂ, Fin 3 → UnitSphere)))).hom
    (complexFundamentalClass (OnePoint ℂ))

private theorem sphereProjection_smooth (i : Fin 3) :
    ContMDiff (sphereProductModel (Fin 3)) 𝓘(ℝ, ℂ) ∞ (sphereProjection 3 i) := by
  simpa only [sphereProjection, ContinuousMap.coe_mk, Function.comp_def,
    roundRiemannSphere_symm_apply] using
      (roundRiemannSphere.symm.contMDiff.of_le (by simp)).comp
        (contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓡 2) (i := i))

private theorem sphereClass_projection
    (u : HolomorphicSphere (potentialProductStructure (Fin 3))) (i : Fin 3) :
    (sphereChernHomologyFunctor.map (TopCat.ofHom (sphereProjection 3 i))).hom
        (blockSphereClass u) =
      (sphereChernHomologyFunctor.map
        (TopCat.ofHom ((sphereProjection 3 i).comp
          (⟨u.val, u.property.1.continuous⟩ : C(OnePoint ℂ, Fin 3 → UnitSphere))))).hom
        (complexFundamentalClass (OnePoint ℂ)) := by
  unfold blockSphereClass
  rw [TopCat.ofHom_comp, Functor.map_comp]
  rfl

/-- The actual native block sphere area is two pi times V2's actual product Chern number. -/
theorem block_sphere_area_eq_two_pi_mul_chern
    (u : HolomorphicSphere (potentialProductStructure (Fin 3))) :
    u.area (sphereProductForm (Fin 3)) =
      (2 * Real.pi) * (NativeInterface.V2.sphereProductChern 3 (blockSphereClass u) : ℝ) := by
  let v : C(OnePoint ℂ, Fin 3 → UnitSphere) := ⟨u.val, u.property.1.continuous⟩
  let f (i : Fin 3) := (sphereProjection 3 i).comp v
  have hf (i : Fin 3) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i) :=
    (sphereProjection_smooth i).comp u.property.1
  let φ (i : Fin 3) : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) :=
    SmoothForm.mpullback (fun z ↦ u.val z i)
      ((contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓡 2)).comp u.property.1) sphereAreaForm
  have hφ (i : Fin 3) : φ i =
      SmoothForm.mpullback (f i) (hf i)
        ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm) := by
    have heq : (sphereDiffeomorph : OnePoint ℂ → UnitSphere) ∘ f i =
        fun z ↦ u.val z i := by
      funext z
      change roundRiemannSphere (OnePoint.homeomorphSphere.symm (u.val z i)) = _
      rw [roundRiemannSphere_apply, Homeomorph.apply_symm_apply]
    have h := SmoothForm.mpullback_mpullback (f i) sphereDiffeomorph
      (hf i) sphereDiffeomorph.contMDiff sphereAreaForm
    rw [sphereDiffeomorph_pullback] at h
    simpa only [heq, φ, sphereForm] using h.symm
  have hi (i : Fin 3) : integralTopForm riemannSphereOrientation (φ i).val =
      (2 * Real.pi) * (liftedRiemannSphereTangentChern
        ((sphereChernHomologyFunctor.map (TopCat.ofHom (sphereProjection 3 i))).hom
          (blockSphereClass u)) : ℝ) := by
    rw [hφ, SmoothForm.coe_mpullback, SmoothForm.smul_toRoughForm,
      sphereClass_projection]
    exact riemannSphere_integral_eq_two_pi_mul_tangentChern (f i) (hf i)
  have hsum : SmoothForm.mpullback u.val u.property.1 (sphereProductForm (Fin 3)) =
      φ 0 + φ 1 + φ 2 := by
    rw [sphereProductForm, Fin.sum_univ_three, map_add, map_add]
    simp only [SmoothForm.mpullback_mpullback]
    rfl
  have harea : u.area (sphereProductForm (Fin 3)) =
      integralTopForm riemannSphereOrientation
        (SmoothForm.mpullback u.val u.property.1 (sphereProductForm (Fin 3))).val := by
    rw [HolomorphicSphere.area, SmoothForm.coe_mpullback]
    exact (JainFirst.SphereAreaComparison.integral_eq_affine_area
      (sphereProductForm (Fin 3)) u.property.1).symm
  rw [harea, hsum, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace riemannSphereOrientation
      (((φ 0).isSmoothForm.add (φ 1).isSmoothForm).of_le (by simp))
      ((φ 2).isSmoothForm.of_le (by simp)),
    integralTopForm_add_of_compactSpace riemannSphereOrientation
      ((φ 0).isSmoothForm.of_le (by simp)) ((φ 1).isSmoothForm.of_le (by simp)),
    hi, hi, hi, productChern_eq_sum, Fin.sum_univ_three]
  change (2 * Real.pi) * (liftedSphereTangentChern _ : ℝ) +
      (2 * Real.pi) * (liftedSphereTangentChern _ : ℝ) +
      (2 * Real.pi) * (liftedSphereTangentChern _ : ℝ) = _
  push_cast
  ring

/-- Every nonconstant actual native block sphere has actual Chern number at least two. -/
theorem block_sphere_two_le_chern
    (u : HolomorphicSphere (potentialProductStructure (Fin 3)))
    (hu : ∃ x y, u.val x ≠ u.val y) :
    2 ≤ NativeInterface.V2.sphereProductChern 3 (blockSphereClass u) := by
  have h := block_sphere_four_pi_le_area u hu
  rw [block_sphere_area_eq_two_pi_mul_chern] at h
  have hreal : (2 : ℝ) ≤ NativeInterface.V2.sphereProductChern 3 (blockSphereClass u) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hreal

end JainFirst.Native.Slice.Block
