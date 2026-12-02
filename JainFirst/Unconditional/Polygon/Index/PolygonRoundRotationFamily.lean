module

public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all JainFirst.Floer.Polygon

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.TorusLuneSymmetry
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.PolygonExpandedFamily
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.OrientedCover
import Mathlib.Topology.Piecewise
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-! Rotation frames on filled discs and continuous removal of the selected
polygon end cutoff. The cutoff homotopy preserves total reality of the
literal selected boundary condition. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold MatrixGroups Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre


section RoundRotationFamily

variable {Eg : Type} [Fintype Eg]
local notation "Dt" => Dart Eg
local notation "Iₛ" => sphereProductModel Dt
local notation "P" => Dt → UnitSphere
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The literal rotating tangent vector is a continuous section over any
continuous family of actual round rotations. -/
theorem continuous_roundRotationTangentBundle {A : Type} [TopologicalSpace A] (p : P)
    (rot : C(A, Dt → SO₃)) (v : C(A, Fibre)) :
    Continuous (fun w : A ↦ (⟨TiltedTorus.productRotation (rot w) p,
      graphPolygonRotationTangent p (rot w) (v w)⟩ : TangentBundle Iₛ P)) := by
  let E := Dt → Vec3
  let Mdl := 𝓘(ℝ, E)
  let U := sphereProductAmbientOpen Dt
  let R' (w : A) := fun j ↦ (rot w j : M₃)
  let pos (w : A) := TiltedTorus.productRotation (rot w) p
  let base (w : A) := sphereProductInclusion Dt (pos w)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let vec (w : A) := fun j ↦ e.symm (graphPolygonRotatedDirection p (R' w) (v w) j)
  have hR' : Continuous R' := continuous_pi fun j ↦ continuous_subtype_val.comp ((continuous_apply j).comp rot.continuous)
  have hpos : Continuous pos := by
    apply continuous_pi
    intro j
    have hraw := (continuous_apply j).comp hR'
    have h : Continuous (fun w : A ↦ ofLp (pos w j : Vec3)) := by
      have hc : Continuous (fun x : M₃ ↦ x *ᵥ ofLp (p j : Vec3)) :=
        continuous_id.matrix_mulVec continuous_const
      refine (hc.comp hraw).congr ?_
      intro w
      exact (TiltedTorus.sphereRotation_coordinates (rot w j) (p j)).symm
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp h).subtype_mk _
  have hb : Continuous base := (sphereProductInclusion_contMDiff Dt).continuous.comp hpos
  have hvecRaw : Continuous (fun w : A ↦ graphPolygonRotatedDirection p (R' w) (v w)) :=
    (contDiff_graphPolygonRotatedDirection (k := ∞) p).continuous.comp (hR'.prodMk v.continuous)
  have hv : Continuous vec := continuous_pi fun j ↦ e.symm.continuous.comp ((continuous_apply j).comp hvecRaw)
  let input (w : A) : TangentBundle Mdl E := ⟨base w, vec w⟩
  have hinput : Continuous input :=
    (tangentBundleModelSpaceHomeomorph Mdl).symm.continuous.comp (hb.prodMk hv)
  have hN (w : A) : ContinuousAt (tangentMap Mdl Iₛ (sphereProductNormalize Dt)) (input w) := by
    have hm : base w ∈ U := sphereProductInclusion_mem_ambientOpen Dt (pos w)
    exact (((contMDiffOn_sphereProductNormalize Dt) _ hm).contMDiffAt
      (U.isOpen.mem_nhds hm)).continuousAt_tangentMap (by simp)
  rw [continuous_iff_continuousAt]
  intro w
  refine ((hN w).comp hinput.continuousAt).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hy : sphereProductNormalize Dt (base z) = pos z := sphereProductNormalize_inclusion Dt (pos z)
  have hv : (mfderiv Mdl Iₛ (sphereProductNormalize Dt) (base z) (vec z) : Fibre) =
      graphPolygonRotationTangent p (rot z) (v z) := by
    have hrw : vec z = mfderiv Iₛ Mdl (sphereProductInclusion Dt) (pos z)
        (graphPolygonRotationTangent p (rot z) (v z)) := by
      change (fun j ↦ e.symm (graphPolygonRotatedDirection p (fun k ↦ (rot z k : M₃)) (v z) j)) = _
      rw [graphPolygonRotatedDirection_eq]
      funext j
      rw [sphereProductInclusion_mfderiv_apply, dartRawTangent, sphereRawTangent]
      exact toLp_ofLp _ _
    rw [hrw]
    exact sphereProductNormalize_mfderiv_inclusion Dt (pos z) _

  change (⟨sphereProductNormalize Dt (base z),
    (mfderiv Mdl Iₛ (sphereProductNormalize Dt) (base z) (vec z) : Fibre)⟩ : TangentBundle Iₛ P) = _
  exact congrArg₂ (fun (y : P) (w : Fibre) ↦ (⟨y,w⟩ : TangentBundle Iₛ P)) hy hv

end RoundRotationFamily
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.continuous_roundRotationTangentBundle
