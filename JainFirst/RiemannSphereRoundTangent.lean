module

public import JainFirst.TrineSphereLocalDegree
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import all JainFirst.TrineAreaPrimitive
import all JainFirst.TrineDiscArea
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Topology.FiberBundle.Separation

/-!
# The complex sphere atlas on the round sphere

The round-sphere homeomorphism used by the explicit discs is the real-analytic inverse
stereographic projection with the transverse coordinates `(re z, -im z)`.
-/

public noncomputable section

open Bundle WithLp TauCeti
open scoped ContDiff InnerProductSpace Manifold ComplexConjugate TauCeti.ComplexManifold

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

private def roundEquatorialMap : ℂ →ₗ[ℝ] Vec3 where
  toFun z := toLp 2 ![z.re, -z.im, 0]
  map_add' z w := by
    apply ofLp_injective (p := 2)
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' r z := by
    apply ofLp_injective (p := 2)
    ext i
    fin_cases i <;> simp

private theorem roundEquatorialMap_apply (z : ℂ) :
    ofLp (roundEquatorialMap z) = ![z.re, -z.im, 0] := rfl

private theorem mem_roundEquator_iff (v : Vec3) :
    v ∈ (ℝ ∙ (roundSphereNorth : Vec3))ᗮ ↔ ofLp v 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  change (∑ i : Fin 3, ⟪ofLp (roundSphereNorth : Vec3) i, ofLp v i⟫_ℝ) = 0 ↔ _
  rw [roundSphereNorth_coordinates, Fin.sum_univ_three]
  simp

private def roundEquatorialIsometry : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (roundSphereNorth : Vec3))ᗮ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := roundEquatorialMap.codRestrict _ (fun z => by
        rw [mem_roundEquator_iff, roundEquatorialMap_apply]
        rfl)
      norm_map' := fun z => by
        change ‖roundEquatorialMap z‖ = ‖z‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
        rw [Fin.sum_univ_three]
        change (ofLp (roundEquatorialMap z) 0 ^ 2 + ofLp (roundEquatorialMap z) 1 ^ 2 +
          ofLp (roundEquatorialMap z) 2 ^ 2) = _
        rw [roundEquatorialMap_apply]
        simp [pow_two] } (fun v => by
          refine ⟨⟨ofLp v.val 0, -ofLp v.val 1⟩, Subtype.ext ?_⟩
          apply ofLp_injective (p := 2)
          change ofLp (roundEquatorialMap _) = _
          rw [roundEquatorialMap_apply]
          have hv := (mem_roundEquator_iff v.val).mp v.property
          ext i
          fin_cases i <;> simp [hv])

/-- The stereographic diffeomorphism with the signs used by the explicit sphere discs. -/
def roundRiemannSphere : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℝ, ℂ), 𝓡 2⟯ UnitSphere :=
  OnePoint.diffeomorphSphere roundSphereNorth roundEquatorialIsometry

/-- The stereographic diffeomorphism agrees with the sphere homeomorphism on every point. -/
@[simp]
theorem roundRiemannSphere_apply (x : OnePoint ℂ) :
    roundRiemannSphere x = OnePoint.homeomorphSphere x := by
  induction x using OnePoint.rec with
  | infty =>
      rw [roundRiemannSphere]
      exact (OnePoint.diffeomorphSphere_infty _ _).trans
        roundSphereNorth_eq_homeomorphSphere_infty
  | coe z =>
      apply Subtype.ext
      apply ofLp_injective (p := 2)
      rw [roundRiemannSphere, OnePoint.coe_diffeomorphSphere_coe,
        OnePoint.coe_homeomorphSphere, ofLp_toLp, OnePoint.sphereCoords_coe, Complex.sq_norm]
      rw [ofLp_smul, ofLp_add, ofLp_smul, ofLp_smul, roundSphereNorth_coordinates]
      change _ • (2 • ofLp (roundEquatorialMap z) + _ • _) = _
      rw [roundEquatorialMap_apply]
      ext i
      fin_cases i <;> simp

/-- Inverse stereographic coordinates for the round-sphere homeomorphism. -/
@[simp]
theorem roundRiemannSphere_symm_apply (x : UnitSphere) :
    roundRiemannSphere.symm x = OnePoint.homeomorphSphere.symm x := by
  apply OnePoint.homeomorphSphere.injective
  rw [← roundRiemannSphere_apply, Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

local notation "Iℝ" => 𝓘(ℝ, ℂ)

/-- The complex sphere's round form is the pullback of the outward sphere area form. -/
theorem mpullback_roundRiemannSphere_sphereAreaForm :
    mpullback Iℝ (𝓡 2) roundRiemannSphere sphereAreaForm.val =
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm).val := by
  let α := SmoothForm.mpullback roundRiemannSphere
    (roundRiemannSphere.contMDiff.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)) sphereAreaForm
  let β := (4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm
  let G := ℂ [⋀^Fin 2]→L[ℝ] ℝ
  have hα : α.val = mpullback Iℝ (𝓡 2) roundRiemannSphere sphereAreaForm.val :=
    SmoothForm.coe_mpullback _ _ _
  have hfinite (z : ℂ) : α.val (z : OnePoint ℂ) = β.val (z : OnePoint ℂ) := by
    apply complexTwoForms_ext
    have hfun : (fun y : ℂ => ((1 * y : ℂ) : OnePoint ℂ)) = ((↑) : ℂ → OnePoint ℂ) := by
      funext y
      rw [one_mul]
    have hcoe' := hasMFDerivAt_affineMul 1 z
    rw [hfun] at hcoe'
    have hcoe : mfderiv Iℝ Iℝ ((↑) : ℂ → OnePoint ℂ) z = ContinuousLinearMap.id ℝ ℂ := by
      refine hcoe'.mfderiv.trans (ContinuousLinearMap.ext fun v => ?_)
      change v * 1 = v
      exact mul_one v
    have ha : (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘ ((↑) : ℂ → OnePoint ℂ) =
        roundAffineChart := funext fun w => roundRiemannSphere_apply (w : OnePoint ℂ)
    have hd : mfderiv Iℝ (𝓡 2) roundAffineChart z =
        mfderiv Iℝ (𝓡 2) roundRiemannSphere (z : OnePoint ℂ) := by
      rw [← ha, mfderiv_comp z (roundRiemannSphere.mdifferentiable (by simp) _)
        hcoe'.mdifferentiableAt, hcoe]
      rfl
    let x : OnePoint ℂ := z
    let v : TangentSpace Iℝ x := (1 : ℂ)
    let w : TangentSpace Iℝ x := Complex.I
    have he : mpullback Iℝ (𝓡 2) roundRiemannSphere sphereAreaForm.val x ![v, w] =
        β.val x ![v, w] := by
      have hl : mpullback Iℝ (𝓡 2) roundRiemannSphere sphereAreaForm.val x ![v, w] =
          mpullback Iℝ (𝓡 2) roundAffineChart sphereAreaForm.val z
            ![((1 : ℂ) : TangentSpace Iℝ z), Complex.I] := by
        rw [mpullback_apply_pair, mpullback_apply_pair]
        have hp : roundRiemannSphere x = roundAffineChart z := congrFun ha z
        change sphereAreaForm.val (roundRiemannSphere x)
          ![mfderiv Iℝ (𝓡 2) roundRiemannSphere x v,
            mfderiv Iℝ (𝓡 2) roundRiemannSphere x w] = _
        rw [← hd, hp]
        rfl
      rw [hl, mpullback_roundAffineChart_sphereAreaForm]
      change _ = (4 * Real.pi : ℝ) * OnePoint.fubiniStudyForm.val x ![v, w]
      rw [← SmoothBundleForm.eval₂_apply]
      change _ = (4 * Real.pi : ℝ) *
        OnePoint.fubiniStudyForm.eval₂ (z : OnePoint ℂ) (1 : ℂ) Complex.I
      rw [OnePoint.eval₂_fubiniStudyForm_coe, OnePoint.fubiniStudyDensity_def]
      simp only [map_one, one_mul, Complex.I_im, mul_one]
      rw [Complex.normSq_eq_norm_sq]
      field_simp [Real.pi_ne_zero]
    exact (congrArg (fun a : TangentSpace Iℝ x [⋀^Fin 2]→L[ℝ] ℝ => a ![v, w])
      (congrFun hα x)).trans he
  have h : (fun x => TotalSpace.mk' G x (α.val x)) =
      (fun x => TotalSpace.mk' G x (β.val x)) :=
    OnePoint.denseRange_coe.equalizer α.contMDiff.continuous β.contMDiff.continuous
      (funext fun z => congrArg (TotalSpace.mk' G (z : OnePoint ℂ)) (hfinite z))
  rw [← hα]
  funext x
  exact TotalSpace.mk_injective x (congr_fun h x)

end JainFirst
