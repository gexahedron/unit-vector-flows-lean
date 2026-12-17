module

public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# A genuine ambient retraction for every finite graph sphere product

The original coordinatewise sphere inclusion reads exactly the native
tangent norm. The scalar radial normalization is constructed directly
from the proved smooth normalization on the complement of zero. Applying
it in each actual ambient coordinate gives a smooth retraction on the
open set where no coordinate vanishes, including the empty product.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti TopologicalSpace
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

local instance graphDiscEndpointTransportAmbientSphereFinrank :
    Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

private abbrev graphDiscEndpointTransportScalarOpen : Opens Vec3 :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

private def graphDiscEndpointTransportRadialOnOpen
    (x : graphDiscEndpointTransportScalarOpen) : UnitSphere :=
  ⟨NormedSpace.normalize (x : Vec3),
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize x.property)⟩

private def graphDiscEndpointTransportRadial : Vec3 → UnitSphere :=
  Function.extend (Subtype.val : graphDiscEndpointTransportScalarOpen → Vec3)
    graphDiscEndpointTransportRadialOnOpen
    (fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩)

private theorem contMDiffOn_graphDiscEndpointTransportRadial :
    ContMDiffOn 𝓘(ℝ, Vec3) (𝓡 2) ∞ graphDiscEndpointTransportRadial
      (graphDiscEndpointTransportScalarOpen : Set Vec3) := by
  have h : ContMDiff 𝓘(ℝ, Vec3) (𝓡 2) ∞ graphDiscEndpointTransportRadialOnOpen :=
    TauCeti.contMDiff_normalize_compl_zero.codRestrict_sphere
      (fun x ↦ mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize x.property))
  intro x hx
  exact ((h ⟨x, hx⟩).extend_subtypeVal
    (fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩)).contMDiffWithinAt

private theorem graphDiscEndpointTransportRadial_sphere (x : UnitSphere) :
    graphDiscEndpointTransportRadial (x : Vec3) = x := by
  let y : graphDiscEndpointTransportScalarOpen :=
    ⟨(x : Vec3), ne_zero_of_mem_unit_sphere x⟩
  have h := Subtype.val_injective.extend_apply graphDiscEndpointTransportRadialOnOpen
    (fun _ ↦ (⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩ : UnitSphere)) y
  change graphDiscEndpointTransportRadial (x : Vec3) =
    graphDiscEndpointTransportRadialOnOpen y at h
  exact h.trans (Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp x.property)))

/-- The literal original inclusion of every graph sphere coordinate. -/
def graphDiscEndpointTransportInclusion (ι : Type) : (ι → UnitSphere) → ι → Vec3 :=
  sphereProductInclusion ι

theorem contMDiff_graphDiscEndpointTransportInclusion (ι : Type) [Fintype ι] :
    ContMDiff (sphereProductModel ι) 𝓘(ℝ, ι → Vec3) ∞
      (graphDiscEndpointTransportInclusion ι) :=
  sphereProductInclusion_contMDiff ι

/-- The actual inclusion differential reads the original sup tangent
norm, with no change of the graph's sphere-coordinate model. -/
theorem norm_mvfderiv_graphDiscEndpointTransportInclusion (ι : Type) [Fintype ι]
    (x : ι → UnitSphere) (v : TangentSpace (sphereProductModel ι) x) :
    ‖mvfderiv (sphereProductModel ι) (graphDiscEndpointTransportInclusion ι) x v‖ =
      ‖tangentSpaceCastModel (sphereProductModel ι) x v‖ :=
  norm_mvfderiv_sphereProductInclusion ι x v

/-- The finite ambient open set on which every coordinate admits the
original smooth radial normalization. -/
def graphDiscEndpointTransportAmbientOpen (ι : Type) : Set (ι → Vec3) :=
  Set.pi Set.univ (fun _ : ι ↦ (graphDiscEndpointTransportScalarOpen : Set Vec3))

theorem isOpen_graphDiscEndpointTransportAmbientOpen (ι : Type) [Fintype ι] :
    IsOpen (graphDiscEndpointTransportAmbientOpen ι) :=
  isOpen_set_pi Set.finite_univ (fun _ _ ↦ graphDiscEndpointTransportScalarOpen.isOpen)

/-- Apply the exact sphere radial retraction in every original ambient
coordinate, including the unique map when the index type is empty. -/
def graphDiscEndpointTransportNormalize (ι : Type) : (ι → Vec3) → ι → UnitSphere :=
  fun x i ↦ graphDiscEndpointTransportRadial (x i)

theorem contMDiffOn_graphDiscEndpointTransportNormalize (ι : Type) [Fintype ι] :
    ContMDiffOn 𝓘(ℝ, ι → Vec3) (sphereProductModel ι) ∞
      (graphDiscEndpointTransportNormalize ι) (graphDiscEndpointTransportAmbientOpen ι) := by
  apply contMDiffOn_pi_iff.2
  intro i
  let ev := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Vec3) i
  exact contMDiffOn_graphDiscEndpointTransportRadial.comp ev.contDiff.contMDiff.contMDiffOn
    (show MapsTo ev (graphDiscEndpointTransportAmbientOpen ι)
        graphDiscEndpointTransportScalarOpen from
      fun _ hx ↦ hx i (Set.mem_univ i))

theorem graphDiscEndpointTransportInclusion_mem (ι : Type) (x : ι → UnitSphere) :
    graphDiscEndpointTransportInclusion ι x ∈ graphDiscEndpointTransportAmbientOpen ι :=
  fun i _ ↦ ne_zero_of_mem_unit_sphere (x i)

theorem graphDiscEndpointTransportNormalize_inclusion (ι : Type) (x : ι → UnitSphere) :
    graphDiscEndpointTransportNormalize ι (graphDiscEndpointTransportInclusion ι x) = x := by
  funext i
  exact graphDiscEndpointTransportRadial_sphere (x i)

end JainFirst.NativeInterface.V2
