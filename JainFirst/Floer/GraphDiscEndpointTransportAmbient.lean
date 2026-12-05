module

public import JainFirst.Floer.RoundDiscHamiltonianTransportRoundAmbient
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.RoundDiscHamiltonianTransportRoundAmbient
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# A genuine ambient retraction for every finite graph sphere product

The original coordinatewise sphere inclusion reads exactly the native
tangent norm. Applying the existing radial normalization in each actual
ambient coordinate gives a smooth retraction on the open set where no
coordinate vanishes. The construction also includes the empty product.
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
  Set.pi Set.univ (fun _ : ι ↦ (O : Set Vec3))

theorem isOpen_graphDiscEndpointTransportAmbientOpen (ι : Type) [Fintype ι] :
    IsOpen (graphDiscEndpointTransportAmbientOpen ι) :=
  isOpen_set_pi Set.finite_univ (fun _ _ ↦ O.isOpen)

/-- Apply the exact sphere radial retraction in every original ambient
coordinate, including the unique map when the index type is empty. -/
def graphDiscEndpointTransportNormalize (ι : Type) : (ι → Vec3) → ι → UnitSphere :=
  fun x i ↦ rad (x i)

theorem contMDiffOn_graphDiscEndpointTransportNormalize (ι : Type) [Fintype ι] :
    ContMDiffOn 𝓘(ℝ, ι → Vec3) (sphereProductModel ι) ∞
      (graphDiscEndpointTransportNormalize ι) (graphDiscEndpointTransportAmbientOpen ι) := by
  apply contMDiffOn_pi_iff.2
  intro i
  let ev := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Vec3) i
  exact contMDiffOn_rad.comp ev.contDiff.contMDiff.contMDiffOn
    (show MapsTo ev (graphDiscEndpointTransportAmbientOpen ι) O from
      fun _ hx ↦ hx i (Set.mem_univ i))

theorem graphDiscEndpointTransportInclusion_mem (ι : Type) (x : ι → UnitSphere) :
    graphDiscEndpointTransportInclusion ι x ∈ graphDiscEndpointTransportAmbientOpen ι :=
  fun i _ ↦ ne_zero_of_mem_unit_sphere (x i)

theorem graphDiscEndpointTransportNormalize_inclusion (ι : Type) (x : ι → UnitSphere) :
    graphDiscEndpointTransportNormalize ι (graphDiscEndpointTransportInclusion ι x) = x := by
  funext i
  exact rad_sphere (x i)

end JainFirst.NativeInterface.V2
