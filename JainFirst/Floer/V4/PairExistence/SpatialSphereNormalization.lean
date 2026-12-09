module

public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Smooth radial normalization near the actual round sphere product

The normalization retracts an open ambient neighbourhood to the
literal sphere product. Its differential is a left inverse to the
actual ambient inclusion on the sphere tangent.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (D : Type) [Fintype D]

local notation "Ambient" => (D → Vec3)
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Iₛ" => sphereProductModel D

/-- The open ambient neighbourhood with every sphere coordinate nonzero. -/
def sphereProductAmbientOpen : Opens Ambient :=
  ⟨{y | ∀ d, y d ≠ 0}, by
    have he : {y : Ambient | ∀ d, y d ≠ 0} = ⋂ d, {y : Ambient | y d ≠ 0} := by
      ext y
      simp
    rw [he]
    exact isOpen_iInter_of_finite fun d ↦ isOpen_ne_fun (continuous_apply d) continuous_const⟩

private abbrev spherePuncturedAmbient : Opens Vec3 :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

private def sphereNormalizeOpen (y : spherePuncturedAmbient) : UnitSphere :=
  ⟨NormedSpace.normalize (y : Vec3),
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize y.property)⟩

private theorem contMDiff_sphereNormalizeOpen :
    ContMDiff 𝓘(ℝ, Vec3) (𝓡 2) ∞ sphereNormalizeOpen := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  exact TauCeti.contMDiff_normalize_compl_zero.codRestrict_sphere
    (fun y ↦ mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize y.property))

private def sphereProductNormalizeOpen (y : sphereProductAmbientOpen D) : P :=
  fun d ↦ sphereNormalizeOpen ⟨y.val d, y.property d⟩

private theorem contMDiff_sphereProductNormalizeOpen :
    ContMDiff Iₐ Iₛ ∞ (sphereProductNormalizeOpen D) := by
  apply contMDiff_pi_iff.2
  intro d
  let π : sphereProductAmbientOpen D → spherePuncturedAmbient := fun y ↦ ⟨y.val d, y.property d⟩
  have hπ : ContMDiff Iₐ 𝓘(ℝ, Vec3) ∞ π := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff spherePuncturedAmbient π).1
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d).contDiff.contMDiff.comp
      contMDiff_subtype_val
  exact contMDiff_sphereNormalizeOpen.comp hπ

private def ambientDefaultSpherePoint : P :=
  fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩

/-- Radial normalization on the open nonzero-coordinate neighbourhood.
Only its values on that neighbourhood enter the geometric coefficients. -/
def sphereProductNormalize : Ambient → P :=
  Function.extend (Subtype.val : sphereProductAmbientOpen D → Ambient)
    (sphereProductNormalizeOpen D) (fun _ ↦ ambientDefaultSpherePoint D)

theorem contMDiffOn_sphereProductNormalize :
    ContMDiffOn Iₐ Iₛ ∞ (sphereProductNormalize D) (sphereProductAmbientOpen D : Set Ambient) := by
  intro y hy
  exact ((contMDiff_sphereProductNormalizeOpen D ⟨y, hy⟩).extend_subtypeVal
    (fun _ ↦ ambientDefaultSpherePoint D)).contMDiffWithinAt

/-- Every actual sphere-product point lies in the normalization domain. -/
theorem sphereProductInclusion_mem_ambientOpen (x : P) :
    sphereProductInclusion D x ∈ sphereProductAmbientOpen D := by
  intro d
  exact ne_zero_of_mem_unit_sphere (x d)

theorem sphereProductNormalize_inclusion (x : P) :
    sphereProductNormalize D (sphereProductInclusion D x) = x := by
  have hx := sphereProductInclusion_mem_ambientOpen D x
  let y : sphereProductAmbientOpen D := ⟨sphereProductInclusion D x, hx⟩
  have h := Subtype.val_injective.extend_apply (sphereProductNormalizeOpen D)
    (fun _ ↦ ambientDefaultSpherePoint D) y
  change sphereProductNormalize D (sphereProductInclusion D x) = sphereProductNormalizeOpen D y at h
  rw [h]
  funext d
  exact Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (x d).property))

/-- On the actual native sphere tangent, the derivative of radial
normalization reverses the real ambient derivative of inclusion. -/
theorem sphereProductNormalize_mfderiv_inclusion (x : P) (v : TangentSpace Iₛ x) :
    mfderiv Iₐ Iₛ (sphereProductNormalize D) (sphereProductInclusion D x)
        (mfderiv Iₛ Iₐ (sphereProductInclusion D) x v) =
      tangentSpaceCast Iₛ x (sphereProductNormalize D (sphereProductInclusion D x)) v := by
  have hx := sphereProductInclusion_mem_ambientOpen D x
  have ho := (sphereProductAmbientOpen D).isOpen
  have hN' := ((contMDiffOn_sphereProductNormalize D) _ hx).contMDiffAt (ho.mem_nhds hx)
  have hN := hN'.mdifferentiableAt (by simp)
  have hI := (sphereProductInclusion_contMDiff D).mdifferentiableAt (x := x) (by simp)
  have hd := mfderiv_comp x hN hI
  have hf : sphereProductNormalize D ∘ sphereProductInclusion D = id :=
    funext (sphereProductNormalize_inclusion D)
  rw [hf, mfderiv_id] at hd
  exact (DFunLike.congr_fun hd v).symm

end JainFirst.Floer.V4
