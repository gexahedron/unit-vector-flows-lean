module

public import JainFirst.Unconditional.Polygon.Index.PolygonRoundRotationFamily
public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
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
import TauCeti.Analysis.Normed.Module.ContinuousInverse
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


section RotationComplexFrame

variable {Eg X : Type} [Fintype Eg] [TopologicalSpace X]
local notation "Dt" => Dart Eg
local notation "rk" => Fintype.card Dt
local notation "Iₛ" => sphereProductModel Dt
local notation "P" => Dt → UnitSphere
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "J₀" => potentialProductStructure Dt
local notation "Y" => Fibre →L[ℝ] (Fin rk → ℂ)

/-- Read the physical rotation in the fixed ambient complex coordinates. -/
def roundRotationCoordinates (p : P) (f : C(X,P)) (R : C(X,Dt → SO₃)) (w : X) :
    Fibre ≃L[ℝ] (Dt → ℂ) :=
  (graphPolygonRotationTangent p (R w)).trans
    ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv (by simp) (f w))

private theorem roundRotationCoordinates_I (p : P) (f : C(X,P)) (R : C(X,Dt → SO₃))
    (hR : ∀ w, TiltedTorus.productRotation (R w) p = f w) (w : X) (v : Fibre) :
    roundRotationCoordinates p f R w ((J₀).toEndomorphism p v) =
      Complex.I • roundRotationCoordinates p f R w v := by
  let e (q : P) : Fibre →L[ℝ] (Dt → ℂ) :=
    ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv (by simp) q).toContinuousLinearMap
  change e (f w) (graphPolygonRotationTangent p (R w) ((J₀).toEndomorphism p v)) =
      Complex.I • e (f w) (graphPolygonRotationTangent p (R w) v)
  have he (v' : Fibre) : e (f w) v' = mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) (f w) v' :=
    DFunLike.congr_fun ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv_coe
      (by simp) (x := f w)) v'
  have h := rotationTangent_intertwines p (R w) v
  let J (q : P) : Fibre →L[ℝ] Fibre := (J₀).toEndomorphism q
  change _ = J (TiltedTorus.productRotation (R w) p) (graphPolygonRotationTangent p (R w) v) at h
  rw [hR w] at h
  let v' : Fibre := graphPolygonRotationTangent p (R w) v
  have hI : e (f w) (J (f w) v') = Complex.I • e (f w) v' := by
    rw [he,he]
    exact roundComplexCoordinates_mfderiv_I Dt (f w) v'
  exact (congrArg (fun a : Fibre ↦ e (f w) a) h).trans hI

/-- A continuous gauge commuting with the round reference structure gives
an actual extending complex frame along the physical map. -/
theorem exists_roundComplexFrame_of_rotationGauge (p : P) (f : C(X,P))
    (R : C(X,Dt → SO₃)) (hR : ∀ w, TiltedTorus.productRotation (R w) p = f w)
    (g : C(X,Y)) (hg : ∀ w, (g w).IsInvertible)
    (hG : ∀ w v, g w ((J₀).toEndomorphism p v) = Complex.I • g w v) :
    ∃ (e : (Fin rk → ℂ) ≃L[ℂ] (Dt → ℂ))
      (A : ∀ w : X, (Dt → ℂ) ≃L[ℂ] (roundComplexTangentCore Dt).Fiber (f w)),
      (realSubspace rk).map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) = roundReferencePlane Dt ∧
      (∀ v, Continuous (fun w : X ↦ (⟨f w,A w v⟩ : (roundComplexTangentCore Dt).TotalSpace))) ∧
      ∀ w v, A w (e (g w v)) = roundRotationCoordinates p f R w v := by
  let e : (Fin rk → ℂ) ≃L[ℂ] (Dt → ℂ) :=
    (LinearEquiv.piCongrLeft' ℂ (fun _ : Fin rk ↦ ℂ) (Fintype.equivFin Dt).symm).toContinuousLinearEquiv
  have hgi : Continuous (fun w ↦ (g w).inverse) := g.continuous.clm_inverse hg
  let A₀ (w : X) : (Dt → ℂ) →L[ℝ] (Dt → ℂ) :=
    (roundRotationCoordinates p f R w).toContinuousLinearMap ∘L (g w).inverse ∘L
      (e.symm.toContinuousLinearMap.restrictScalars ℝ)
  have hmap (w : X) (v : Fibre) : A₀ w (e (g w v)) = roundRotationCoordinates p f R w v := by
    change roundRotationCoordinates p f R w ((g w).inverse (e.symm (e (g w v)))) = _
    rw [e.symm_apply_apply, (hg w).inverse_apply_self]
  have hi (w : X) : Injective (A₀ w) :=
    (roundRotationCoordinates p f R w).injective.comp ((hg w).inverse.injective.comp e.symm.injective)
  have hI (w : X) (v : Dt → ℂ) : A₀ w (Complex.I • v) = Complex.I • A₀ w v := by
    let v' := (g w).inverse (e.symm v)
    have he : e (g w v') = v := by
      change e (g w ((g w).inverse (e.symm v))) = v
      rw [(hg w).self_apply_inverse, e.apply_symm_apply]
    rw [← he, ← (e.map_smul Complex.I), ← hG, hmap, hmap, roundRotationCoordinates_I p f R hR]
  let A (w : X) := complexEquivOfCommute (A₀ w).toLinearMap (hI w) (hi w)
  refine ⟨e,A,?_,?_,hmap⟩
  · apply Submodule.ext
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      intro d
      exact hy (Fintype.equivFin Dt d)
    · intro hx
      let y : Fin rk → ℂ := fun j ↦ x ((Fintype.equivFin Dt).symm j)
      refine ⟨y,fun j ↦ hx ((Fintype.equivFin Dt).symm j),?_⟩
      funext j
      change x ((Fintype.equivFin Dt).symm (Fintype.equivFin Dt j)) = x j
      rw [Equiv.symm_apply_apply]
  intro v
  let ξ : C(X,Fibre) := ⟨fun w ↦ (g w).inverse (e.symm v), hgi.clm_apply continuous_const⟩
  have hv : Continuous (fun w : X ↦ (⟨f w, graphPolygonRotationTangent p (R w) (ξ w)⟩ : TangentBundle Iₛ P)) := by
    apply (continuous_roundRotationTangentBundle p R ξ).congr
    intro w
    exact congrArg (fun q : P ↦ (⟨q,graphPolygonRotationTangent p (R w) (ξ w)⟩ : TangentBundle Iₛ P)) (hR w)
  apply (roundComplexTangentCore_continuous_mfderiv Dt f _ hv).congr
  intro w
  change (⟨f w,mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) (f w)
    (graphPolygonRotationTangent p (R w) (ξ w))⟩ : (roundComplexTangentCore Dt).TotalSpace) =
    ⟨f w,A₀ w v⟩
  apply congrArg (fun z : Dt → ℂ ↦ (⟨f w,z⟩ : (roundComplexTangentCore Dt).TotalSpace))
  change mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) (f w)
      (graphPolygonRotationTangent p (R w) (ξ w)) =
    ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv (by simp) (f w)).toContinuousLinearMap
      (graphPolygonRotationTangent p (R w) (ξ w))
  exact (DFunLike.congr_fun ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv_coe
    (by simp) (x := f w)) _).symm

end RotationComplexFrame

end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.exists_roundComplexFrame_of_rotationGauge
