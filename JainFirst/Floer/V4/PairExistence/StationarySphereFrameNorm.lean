module

public import JainFirst.Floer.SphereProduct
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual tangent norms on the round sphere product

The preferred inverse sphere chart has conformal factor one at its center.
The derivative of the ambient inclusion thus reads the native model norm
isometrically, also for the sup norm on a finite product.
-/

public noncomputable section

open Bundle Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-- The differential of round sphere inclusion reads the norm of the preferred
model coordinates at the same point. -/
theorem norm_mvfderiv_unitSphere_coe (x : UnitSphere)
    (v : TangentSpace (𝓡 2) x) :
    ‖mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) x v‖ =
      ‖tangentSpaceCastModel (𝓡 2) x v‖ := by
  let c := (stereographic' 2 (-x)).symm
  have hc : ⇑(extChartAt (𝓡 2) x).symm = c := by
    rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, comp_id, chartAt_sphere]
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c (0 : EuclideanSpace ℝ (Fin 2)) :=
    mdifferentiableAt_atlas_symm (e := stereographic' 2 (-x)) (Exists.intro (-x) rfl) (by simp)
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ ((↑) : UnitSphere → Vec3) :=
    contMDiff_coe_sphere
  have hd := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2))
    ((hi (c 0)).mdifferentiableAt (by simp)) hcd
  rw [mfderiv_eq_fderiv] at hd
  let a := tangentSpaceCastModel (𝓡 2) x v
  have hval :
      fderiv ℝ (((↑) : UnitSphere → Vec3) ∘ c) 0 a =
        mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (c 0)
          (mfderiv (𝓡 2) (𝓡 2) c 0 a) :=
    DFunLike.congr_fun hd a
  have hx0 : extChartAt (𝓡 2) x x = (0 : EuclideanSpace ℝ (Fin 2)) :=
    extChartAt_sphere_apply_self x
  rw [TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm, hx0, hc]
  change ‖fderiv ℝ (((↑) : UnitSphere → Vec3) ∘ c) 0 a‖ = ‖a‖
  let av : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) := a
  let w := mfderiv (𝓡 2) (𝓡 2) c 0 av
  calc
    ‖fderiv ℝ (((↑) : UnitSphere → Vec3) ∘ c) 0 a‖ = ‖w‖ :=
      (congrArg norm hval).trans (norm_tangentSpace_sphere (c 0) w).symm
    _ = Real.sqrt (inner ℝ w w) := norm_eq_sqrt_real_inner w
    _ = ‖a‖ := by
      have h : inner ℝ w w = inner ℝ a a := by
        have hh := inner_mfderiv_stereographic'_symm (-x) (0 : EuclideanSpace ℝ (Fin 2)) a a
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, div_self
          (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_mul] using hh
      exact (congrArg Real.sqrt h).trans (norm_eq_sqrt_real_inner a).symm

/-- The usual ambient inclusion of the specified finite sphere product. -/
def sphereProductInclusion (D : Type) : (D → UnitSphere) → D → Vec3 :=
  fun p i ↦ p i

/-- Coordinatewise smoothness of the actual sphere product inclusion. -/
theorem sphereProductInclusion_contMDiff (D : Type) [Fintype D] :
    ContMDiff (sphereProductModel D) 𝓘(ℝ, D → Vec3) ∞ (sphereProductInclusion D) := by
  apply contMDiff_pi_module_iff.mpr
  intro i
  exact contMDiff_coe_sphere.comp (contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2))

/-- Ambient inclusion reads the sup norm of the exact product model at every point. -/
theorem norm_mvfderiv_sphereProductInclusion (D : Type) [Fintype D] (x : D → UnitSphere)
    (v : TangentSpace (sphereProductModel D) x) :
    ‖mvfderiv (sphereProductModel D) (sphereProductInclusion D) x v‖ =
      ‖tangentSpaceCastModel (sphereProductModel D) x v‖ := by
  let f := sphereProductInclusion D
  have h (i : D) :
      (mvfderiv (sphereProductModel D) f x v) i =
        mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (x i) (v i) := by
    let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) i
    have ha := mfderiv_comp x proj.differentiableAt.mdifferentiableAt
      ((sphereProductInclusion_contMDiff D x).mdifferentiableAt (by simp))
    have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ ((↑) : UnitSphere → Vec3) :=
      contMDiff_coe_sphere
    have hj : ContMDiff (sphereProductModel D) (𝓡 2) ∞ (fun p : D → UnitSphere ↦ p i) :=
      contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2)
    have hb := mfderiv_comp x ((hi (x i)).mdifferentiableAt (by simp))
      ((hj x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at ha
    have he : (proj ∘ f) =
        (((↑) : UnitSphere → Vec3) ∘ fun p : D → UnitSphere ↦ p i) := rfl
    rw [he, hb, TauCeti.mfderiv_apply] at ha
    exact (DFunLike.congr_fun ha v).symm
  change ‖mvfderiv (sphereProductModel D) f x v‖ = ‖tangentSpaceCastModel _ x v‖
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  apply Subtype.ext
  change ‖(mvfderiv (sphereProductModel D) f x v) i‖ =
    ‖tangentSpaceCastModel (𝓡 2) (x i) (v i)‖
  exact (congrArg norm (h i)).trans (norm_mvfderiv_unitSphere_coe (x i) (v i))

variable {T E F : Type} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact continuous family of injective maps is uniformly bounded above
and below on its common finite-dimensional source. -/
theorem exists_norm_bounds_of_compact_injective_family {S : Set T} (hS : IsCompact S)
    (A : T → (E →L[ℝ] F)) (hA : ContinuousOn A S)
    (hinj : ∀ x ∈ S, Injective (A x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ v,
      ‖A x v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖A x v‖ := by
  have hUp := (hS.image_of_continuousOn hA.norm).bddAbove
  obtain ⟨U, hU⟩ := hUp
  let K := S ×ˢ sphere (0 : E) 1
  have hK : IsCompact K := hS.prod (isCompact_sphere _ _)
  have hfst : MapsTo (Prod.fst : T × E → T) K S := fun _ hq ↦ hq.1
  have hM : ContinuousOn (fun q : T × E ↦ ‖A q.1 q.2‖) K :=
    ((hA.comp continuous_fst.continuousOn hfst).clm_apply
      continuous_snd.continuousOn).norm
  by_cases hne : K.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hM
    have hq₁ : ‖q.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq.2
    have hq₂ : A q.1 q.2 ≠ 0 := by
      intro h
      have hzero := hinj q.1 hq.1 (h.trans (map_zero _).symm)
      rw [hzero, norm_zero] at hq₁
      exact zero_ne_one hq₁
    let C := max 1 (max U ‖A q.1 q.2‖⁻¹)
    have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
    refine ⟨C, hC, fun x hx v ↦ ⟨?_, ?_⟩⟩
    · exact ((A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((hU ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right 1 _))) (norm_nonneg _))
    · by_cases hv : v = 0
      · simp [hv]
      · have hz : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
        have hmem : (x, ‖v‖⁻¹ • v) ∈ K :=
          ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hunit⟩
        have hm : ‖A q.1 q.2‖ ≤ ‖A x (‖v‖⁻¹ • v)‖ := hmin hmem
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hz.le),
          ← div_eq_inv_mul] at hm
        have hlower : ‖v‖ ≤ ‖A q.1 q.2‖⁻¹ * ‖A x v‖ := by
          have hqpos : 0 < ‖A q.1 q.2‖ := norm_pos_iff.mpr hq₂
          rw [← div_eq_inv_mul]
          apply (le_div_iff₀ hqpos).2
          rw [mul_comm]
          exact (le_div_iff₀ hz).1 hm
        exact hlower.trans (mul_le_mul_of_nonneg_right
          ((le_max_right U _).trans (le_max_right 1 _)) (norm_nonneg _))
  · refine ⟨1, one_pos, fun x hx v ↦ ?_⟩
    have hv : v = 0 := by
      by_contra h
      have hz : 0 < ‖v‖ := norm_pos_iff.mpr h
      have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
      exact hne ⟨(x, ‖v‖⁻¹ • v), hx, by simpa only [mem_sphere, dist_zero_right] using hunit⟩
    simp [hv]

end JainFirst.Floer.V4
