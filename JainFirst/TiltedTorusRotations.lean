module

public import JainFirst.RiemannSphereRoundTangent
public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.RotationGroup
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all JainFirst.Floer.V4.Cards.PotentialGeometry

/-!
# Rotations are Kähler isometries of the sphere

The double cover `SU(2) → SO(3)` identifies each real rotation with a holomorphic Möbius
transformation. The existing Fubini--Study invariance and stereographic area comparison
give preservation of the round area form. No almost-complex perturbation is involved.
-/

@[expose] public noncomputable section

open Matrix TauCeti WithLp
open scoped ContDiff Manifold MatrixGroups TauCeti.ComplexManifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- A round rotation in its holomorphic projective representation. -/
def projectiveRotation (g : SO₃) : PSL(2, ℂ) := SU2.psuEquivSO3.symm g

/-- The holomorphic action of a round rotation, regarded as a real diffeomorphism. -/
def riemannRotation (g : SO₃) : OnePoint ℂ ≃ₘ⟮Iℝ, Iℝ⟯ OnePoint ℂ where
  toFun x := projectiveRotation g • x
  invFun x := (projectiveRotation g)⁻¹ • x
  left_inv x := inv_smul_smul _ x
  right_inv x := smul_inv_smul _ x
  contMDiff_toFun := by
    change ContMDiff Iℝ Iℝ ∞ (fun x : OnePoint ℂ ↦ projectiveRotation g • x)
    exact contMDiff_const_smul (projectiveRotation g)
  contMDiff_invFun := by
    change ContMDiff Iℝ Iℝ ∞ (fun x : OnePoint ℂ ↦ (projectiveRotation g)⁻¹ • x)
    exact contMDiff_const_smul ((projectiveRotation g)⁻¹)

/-- The project's stereographic diffeomorphism with smooth regularity. -/
def sphereCoordinates : OnePoint ℂ ≃ₘ⟮Iℝ, 𝓡 2⟯ UnitSphere where
  toEquiv := roundRiemannSphere.toEquiv
  contMDiff_toFun := roundRiemannSphere.contMDiff.of_le le_top
  contMDiff_invFun := roundRiemannSphere.symm.contMDiff.of_le le_top

/-- A rotation acting on the actual round sphere of the graph constraints. -/
def sphereRotation (g : SO₃) : UnitSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere :=
  sphereCoordinates.symm.trans ((riemannRotation g).trans sphereCoordinates)

/-- The rotation has exactly the usual three-dimensional matrix action. -/
theorem sphereRotation_coordinates (g : SO₃) (p : UnitSphere) :
    ofLp (sphereRotation g p : Vec3) = (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (p : Vec3) := by
  obtain ⟨u, rfl⟩ := SU2.toSO3_surjective g
  have hg : projectiveRotation (SU2.toSO3 u) = specialUnitaryGroup.toPSL u := by
    have h := SU2.psuEquivSO3.symm_apply_apply
      ((specialUnitaryGroup.toPSL : SU2 →* PSL(2, ℂ)).rangeRestrict u)
    rw [SU2.psuEquivSO3_rangeRestrict] at h
    exact congrArg Subtype.val h
  change ofLp (roundRiemannSphere (projectiveRotation (SU2.toSO3 u) •
    roundRiemannSphere.symm p) : Vec3) = _
  rw [roundRiemannSphere_apply, OnePoint.coe_homeomorphSphere, ofLp_toLp, hg,
    specialUnitaryGroup.sphereCoords_toPSL_smul]
  congr 1
  have h := congrArg (fun x : UnitSphere ↦ ofLp (x : Vec3))
    (roundRiemannSphere.apply_symm_apply p)
  simpa only [roundRiemannSphere_apply, OnePoint.coe_homeomorphSphere, ofLp_toLp] using h

/-- The product-complex sphere structure in the graph's round coordinates. -/
def sphereStructure : SmoothAlmostComplexStructure (𝓡 2) UnitSphere :=
  SmoothAlmostComplexStructure.pullback sphereCoordinates.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))

private theorem pullback_riemannRotation (g : SO₃) :
    SmoothAlmostComplexStructure.pullback (riemannRotation g)
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) =
      SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) := by
  symm
  rw [SmoothAlmostComplexStructure.eq_pullback_iff]
  intro x v
  have hhol : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun x : OnePoint ℂ ↦ projectiveRotation g • x) :=
    (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞) _).mdifferentiable (by simp)
  exact (isPseudoholomorphicAt_iff_mfderiv.mp
    (isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hhol x))).2 v

/-- Every rotation preserves the product complex structure on a round sphere. -/
theorem pullback_sphereRotation_structure (g : SO₃) :
    SmoothAlmostComplexStructure.pullback (sphereRotation g) sphereStructure =
      sphereStructure := by
  rw [sphereStructure, sphereRotation, ← SmoothAlmostComplexStructure.pullback_trans]
  have h : (sphereCoordinates.symm.trans ((riemannRotation g).trans sphereCoordinates)).trans
      sphereCoordinates.symm = sphereCoordinates.symm.trans (riemannRotation g) := by
    ext p
    exact sphereCoordinates.symm_apply_apply _
  rw [h, SmoothAlmostComplexStructure.pullback_trans, pullback_riemannRotation]

private theorem riemannRotation_preserves_area (g : SO₃) :
    mpullback Iℝ Iℝ (riemannRotation g) OnePoint.fubiniStudyForm.val =
      OnePoint.fubiniStudyForm.val := by
  have hg : projectiveRotation g ∈
      (specialUnitaryGroup.toPSL : SU2 →* PSL(2, ℂ)).range :=
    (SU2.psuEquivSO3.symm g).property
  have h := (OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL
    (projectiveRotation g)).2 hg
  rw [← SmoothForm.coe_mpullback (riemannRotation g) (riemannRotation g).contMDiff
    OnePoint.fubiniStudyForm]
  exact congrArg Subtype.val h

/-- Every rotation preserves the outward round area form. -/
theorem mpullback_sphereRotation_area (g : SO₃) :
    mpullback (𝓡 2) (𝓡 2) (sphereRotation g) sphereAreaForm.val = sphereAreaForm.val := by
  have hf := sphereCoordinates.contMDiff.mdifferentiable (by simp)
  have hg := sphereCoordinates.symm.contMDiff.mdifferentiable (by simp)
  have hr := (riemannRotation g).contMDiff.mdifferentiable (by simp)
  change mpullback (𝓡 2) (𝓡 2)
    ((sphereCoordinates ∘ riemannRotation g) ∘ sphereCoordinates.symm) sphereAreaForm.val = _
  rw [mpullback_comp hg (hf.comp hr), mpullback_comp hr hf]
  change mpullback (𝓡 2) Iℝ sphereCoordinates.symm
    (mpullback Iℝ Iℝ (riemannRotation g)
      (mpullback Iℝ (𝓡 2) roundRiemannSphere sphereAreaForm.val)) = _
  rw [mpullback_roundRiemannSphere_sphereAreaForm]
  change mpullback (𝓡 2) Iℝ sphereCoordinates.symm
    (mpullback Iℝ Iℝ (riemannRotation g)
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)) = _
  rw [mpullback_smul, riemannRotation_preserves_area]
  change mpullback (𝓡 2) Iℝ sphereCoordinates.symm
    ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm).val = _
  rw [← mpullback_roundRiemannSphere_sphereAreaForm]
  change mpullback (𝓡 2) Iℝ sphereCoordinates.symm
    (mpullback Iℝ (𝓡 2) sphereCoordinates sphereAreaForm.val) = _
  rw [← mpullback_comp hg hf]
  rw [show (sphereCoordinates ∘ sphereCoordinates.symm : UnitSphere → UnitSphere) = id
    from funext sphereCoordinates.apply_symm_apply, mpullback_id]

/-- A sphere rotation preserves the round metric. -/
theorem isometry_sphereRotation (g : SO₃) : Isometry (sphereRotation g) := by
  let A : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨g.val, g.property.1⟩
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv A
  have he : (sphereRotation g : UnitSphere → UnitSphere) = e.unitSphereEquiv := by
    funext p
    apply Subtype.ext
    apply ofLp_injective (p := 2)
    rw [sphereRotation_coordinates, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    simp only [e, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ofLp_toLp]
    rfl
  rw [he]
  exact e.isometry_unitSphereEquiv

open JainFirst.Floer JainFirst.Floer.V4

/-- Independent rotations of the actual round sphere product. -/
def productRotation {D : Type} [Fintype D] (g : D → SO₃) :
    (D → UnitSphere) ≃ₘ⟮sphereProductModel D, sphereProductModel D⟯ (D → UnitSphere) where
  toFun p i := sphereRotation (g i) (p i)
  invFun p i := (sphereRotation (g i)).symm (p i)
  left_inv p := funext fun i ↦ (sphereRotation (g i)).symm_apply_apply (p i)
  right_inv p := funext fun i ↦ (sphereRotation (g i)).apply_symm_apply (p i)
  contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦
    (sphereRotation (g i)).contMDiff.comp contMDiff_apply
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦
    (sphereRotation (g i)).symm.contMDiff.comp contMDiff_apply

/-- Independent sphere rotations preserve distances in the finite product. -/
theorem isometry_productRotation {D : Type} [Fintype D] (g : D → SO₃) :
    Isometry (productRotation g) :=
  Isometry.piMap (fun i ↦ sphereRotation (g i)) fun i ↦ isometry_sphereRotation (g i)

/-- The product rotation differentiates coordinate by coordinate. -/
theorem mfderiv_productRotation {D : Type} [Fintype D] (g : D → SO₃)
    (p : D → UnitSphere) (v : TangentSpace (sphereProductModel D) p) (i : D) :
    mfderiv (sphereProductModel D) (sphereProductModel D) (productRotation g) p v i =
      mfderiv (𝓡 2) (𝓡 2) (sphereRotation (g i)) (p i) (v i) := by
  have h := (TauCeti.hasMFDerivAt_pi fun i ↦
    ((sphereRotation (g i)).mdifferentiable (by simp) (p i)).hasMFDerivAt.comp p
      (TauCeti.hasMFDerivAt_apply i p)).mfderiv
  exact congrFun (DFunLike.congr_fun h v) i

/-- Independent rotations preserve the project's actual product symplectic form. -/
theorem mpullback_productRotation_form {D : Type} [Fintype D] (g : D → SO₃) :
    SmoothForm.mpullback (productRotation g) (productRotation g).contMDiff
      (sphereProductForm D) = sphereProductForm D := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [SmoothForm.eval₂_mpullback, sphereProductForm_eval, sphereProductForm_eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [mfderiv_productRotation, mfderiv_productRotation]
  have h : SmoothForm.mpullback (sphereRotation (g i)) (sphereRotation (g i)).contMDiff
      sphereAreaForm = sphereAreaForm :=
    Subtype.ext (by
      rw [SmoothForm.coe_mpullback]
      exact mpullback_sphereRotation_area (g i))
  have he := congrArg (fun f : SmoothTwoForm (𝓡 2) UnitSphere ↦ f.eval₂ (p i) (v i) (w i)) h
  rw [SmoothForm.eval₂_mpullback] at he
  exact he

private def riemannProductRotation {D : Type} [Fintype D] (g : D → SO₃) :
    (D → OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, D → ℂ), 𝓘(ℝ, D → ℂ)⟯ (D → OnePoint ℂ) where
  toFun p i := riemannRotation (g i) (p i)
  invFun p i := (riemannRotation (g i)).symm (p i)
  left_inv p := funext fun i ↦ (riemannRotation (g i)).symm_apply_apply (p i)
  right_inv p := funext fun i ↦ (riemannRotation (g i)).apply_symm_apply (p i)
  contMDiff_toFun := by
    rw [← pi_self_model ℝ ℂ D]
    exact contMDiff_pi_iff.2 fun i ↦ (riemannRotation (g i)).contMDiff.comp contMDiff_apply
  contMDiff_invFun := by
    rw [← pi_self_model ℝ ℂ D]
    exact contMDiff_pi_iff.2 fun i ↦ (riemannRotation (g i)).symm.contMDiff.comp contMDiff_apply

private theorem pullback_riemannProductRotation {D : Type} [Fintype D] (g : D → SO₃) :
    SmoothAlmostComplexStructure.pullback (riemannProductRotation g)
        (SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ)) =
      SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ) := by
  symm
  rw [SmoothAlmostComplexStructure.eq_pullback_iff]
  intro x v
  have hhol : MDifferentiable 𝓘(ℂ, D → ℂ) 𝓘(ℂ, D → ℂ)
      (riemannProductRotation g) := by
    rw [← pi_self_model ℂ ℂ D]
    apply mdifferentiable_pi_iff.2
    intro i
    exact ((contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞)
      (projectiveRotation (g i))).mdifferentiable (by simp)).comp (mdifferentiable_apply (i := i))
  exact (isPseudoholomorphicAt_iff_mfderiv.mp
    (isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hhol x))).2 v

/-- Independent rotations preserve the project's actual product complex structure `J₀`. -/
theorem pullback_productRotation_J₀ {D : Type} [Fintype D] (g : D → SO₃) :
    SmoothAlmostComplexStructure.pullback (productRotation g) (potentialProductStructure D) =
      potentialProductStructure D := by
  have h : (productRotation g).trans (potentialSphereCoordinates D) =
      (potentialSphereCoordinates D).trans (riemannProductRotation g) := by
    ext p i
    change roundRiemannSphere.symm (sphereRotation (g i) (p i)) =
      riemannRotation (g i) (roundRiemannSphere.symm (p i))
    exact sphereCoordinates.symm_apply_apply _
  rw [potentialProductStructure, ← SmoothAlmostComplexStructure.pullback_trans, h,
    SmoothAlmostComplexStructure.pullback_trans, pullback_riemannProductRotation]

end JainFirst.TiltedTorus
