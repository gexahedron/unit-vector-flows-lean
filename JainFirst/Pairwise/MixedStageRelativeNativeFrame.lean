module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Pairwise.MixedStageMaslovSections
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.NativeInterface.V2.Data

/-!
# The original compact mixed strip in the native determinant bundle

The forward height differential stays in the extending complex frame.
The proper-stage tangent planes are read on the original lower and upper
supports, not on the straightened square. Smoothness of the ambient
spatial tube provides continuity also on the complete chord faces.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti Matrix NormedSpace WithLp LieAlgebra.Orthogonal
open scoped ContDiff Manifold TauCeti.ComplexManifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "𝔐" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "U" => u.straightened axes
local notation "Jmodel" => StripProductTransport.modelStructure (u := U)
@[expose] def mixedStageRelativeEdge (b : Bool) : ChordInterval :=
  if b then chordFinish else chordStart

local notation "edge" b:max => mixedStageRelativeEdge b

include φ in
/-- The actual centre frame, including forward height flow, is jointly
continuous in the native tangent bundle on the entire compactification. -/
theorem continuous_mixedStageRelativeCentreFrame_totalSpace :
    Continuous (fun z : Square × Fibre ↦
      (⟨u.map z.1, mixedStageCompatibleCoreSpatialCentreFrame G axes u T z.1 z.2⟩ : TangentBundle Iₛ 𝔐)) := by
  have hD : Continuous (fun z : Square × Fibre ↦
      fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes u)
        (mixedStageCompatibleCoreSpatialFeatures G axes u T z.1, 0) z.2) :=
    ((contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes u).continuous.comp
      (((mixedStageCompatibleCoreSpatialFeatures G axes u T).continuous.comp continuous_fst).prodMk
        continuous_const)).clm_apply continuous_snd
  let H (z : Square × Fibre) : TangentBundle 𝓘(ℝ, Ambient) Ambient :=
    ⟨sphereProductInclusion D (u.map z.1),
      mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (u.map z.1)
        (mixedStageCompatibleCoreSpatialCentreFrame G axes u T z.1 z.2)⟩
  have hH : Continuous H := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Ambient)).symm.continuous.comp
      (((sphereProductInclusion_contMDiff D).continuous.comp
        (u.map.continuous.comp continuous_fst)).prodMk
          (hD.congr fun z ↦ mixedStageCompatibleCoreSpatialVertical_eq_centreFrame G φ axes u T z.1 z.2))
  have hN : Continuous (fun z : Square × Fibre ↦
      tangentMap 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (H z)) := by
    apply continuous_iff_continuousAt.2
    intro z
    have hp := sphereProductInclusion_mem_ambientOpen D (u.map z.1)
    have hs := ((contMDiffOn_sphereProductNormalize D) _ hp).contMDiffAt
      ((sphereProductAmbientOpen D).isOpen.mem_nhds hp)
    exact (hs.continuousAt_tangentMap (by simp)).comp hH.continuousAt
  refine hN.congr fun z ↦ ?_
  apply TotalSpace.ext
  · exact sphereProductNormalize_inclusion D (u.map z.1)
  · apply heq_of_eq
    exact sphereProductNormalize_mfderiv_inclusion D (u.map z.1)
      (mixedStageCompatibleCoreSpatialCentreFrame G axes u T z.1 z.2)

variable (e : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → ℂ))
  (he : ∀ x, e (StripProductTransport.modelStructure
    (u := u.straightened axes) x) = Complex.I • e x)

private def spatialComplexFrameReal (q : Square) : (D → ℂ) ≃L[ℝ] (D → ℂ) :=
  e.symm.trans ((mixedStageCompatibleCoreSpatialCentreFrame G axes u T q).trans
    (sphereProductComplexCoordinateFrame D (u.map q)))

include he in
private theorem spatialComplexFrameReal_intertwines (q : Square) (x : D → ℂ) :
    spatialComplexFrameReal G axes u T e q (Complex.I • x) =
      Complex.I • spatialComplexFrameReal G axes u T e q x := by
  have hInv : e.symm (Complex.I • x) = Jmodel (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  change sphereProductComplexCoordinateFrame D (u.map q)
    (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q (e.symm (Complex.I • x))) = _
  rw [hInv, mixedStageCompatibleCoreSpatialCentreFrame_intertwines_round,
    sphereProductComplexCoordinateFrame_intertwines]
  rfl

/-- The extending complex frame of the original strip, with the forward
Hamiltonian-flow derivative retained. -/
def mixedStageRelativeComplexFrame (q : Square) : (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  (LinearEquiv.ofBijective
    ((spatialComplexFrameReal G axes u T e q).toLinearMap.complexOfMapISmul
      (spatialComplexFrameReal_intertwines G axes u T e he q))
    (by
      rw [LinearMap.coe_complexOfMapISmul]
      exact (spatialComplexFrameReal G axes u T e q).bijective)).toContinuousLinearEquiv

/-- Its value is the literal native centre frame in the fixed ambient complex
coordinates. -/
theorem mixedStageRelativeComplexFrame_apply (q : Square) (x : D → ℂ) :
    mixedStageRelativeComplexFrame G axes u T e he q x =
      sphereProductComplexCoordinateFrame D (u.map q)
        (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q (e.symm x)) := by
  unfold mixedStageRelativeComplexFrame
  change ((spatialComplexFrameReal G axes u T e q).toLinearMap.complexOfMapISmul
    (spatialComplexFrameReal_intertwines G axes u T e he q)) x = _
  rw [LinearMap.coe_complexOfMapISmul]
  rfl

include φ in
/-- The complex frame is continuous in the actual common ambient tangent
core, including both Hamiltonian chord faces. -/
theorem continuous_mixedStageRelativeComplexFrame_totalSpace :
    Continuous (fun z : Square × (D → ℂ) ↦
      (⟨u.map z.1, mixedStageRelativeComplexFrame G axes u T e he z.1 z.2⟩ :
        (sphereProductComplexTangentCore D).TotalSpace)) := by
  let g : C(Square × (D → ℂ), 𝔐) :=
    ⟨fun z ↦ u.map z.1, u.map.continuous.comp continuous_fst⟩
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩ g
    (fun z ↦ mixedStageRelativeComplexFrame G axes u T e he z.1 z.2)).2
  have hT := (continuous_mixedStageRelativeCentreFrame_totalSpace G φ axes u T).comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  have hC := (potentialSphereCoordinates D).contMDiff.continuous_tangentMap (by simp)
  have h := (TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ)
    (D → OnePoint ℂ)).symm.continuous.comp (hC.comp hT)
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap,
    TangentBundle.restrictScalarsHomeomorph_symm_apply]
  apply congrArg (fun a : D → ℂ ↦
    (⟨potentialSphereCoordinates D (u.map z.1), a⟩ :
      (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace))
  rw [mixedStageRelativeComplexFrame_apply, sphereProductComplexCoordinateFrame_apply]
  rfl


/-- The selected height straightening and the physical flow cancel exactly at
each of the two compactified edges. -/
theorem mixedStageRelativeEdgePoint_eq (b : Bool) (s : ℝ) :
    mixedStageCompatibleCoreSpatialEdgePoint G axes u b s =
      u.map (stripParameter s, edge b) := by
  cases b
  · have h := u.straightened_forward axes (stripParameter s, chordStart)
    change chordFlow (mixedStageRoundData axes) 0 0
      (U (stripParameter s, chordStart)) = u.map (stripParameter s, chordStart) at h
    rw [chordFlow_self] at h
    exact h
  · exact mixedStageCompatibleCoreSpatialCentrePoint_eq G axes u (stripParameter s, chordFinish)

/-- On each true edge the compact centre frame is the analytic boundary
frame, with no change of labels or intermediate frame. -/
theorem mixedStageRelativeCentreFrame_eq_edge (b : Bool) (s : ℝ) (x : Fibre) :
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes u T
      (stripParameter s, edge b) x) =
    (show Fibre from mixedStageCompatibleCoreSpatialEdgeFrame G axes u T b s x) := by
  rw [mixedStageCompatibleCoreSpatialCentreFrame_apply]
  cases b
  · let Q := fun d : D ↦ sphereHeightRotation (axes d) 0
    have hR : (TiltedTorus.productRotation Q : 𝔐 → 𝔐) = id := by
      funext y
      have hFlow := mixedStage_chordFlow_eq_axisRotation axes 0
      have hRot : graphAxisRotation (fun d ↦ ofLp (axes d)) 0 = TiltedTorus.productRotation Q := by
        simp only [graphAxisRotation, toLp_ofLp, Q]
      exact ((DFunLike.congr_fun hRot y).symm.trans
        (congrFun hFlow y).symm).trans (chordFlow_self (mixedStageRoundData axes) 0 y)
    change mfderiv Iₛ Iₛ (TiltedTorus.productRotation Q) (U (stripParameter s, chordStart))
      (T.tangentFromModel (stripParameter s, chordStart) x) = _
    rw [hR, mfderiv_id]
    rfl
  · let Q := fun d : D ↦ sphereHeightRotation (axes d) 1
    let p : Square := (stripParameter s, chordFinish)
    change mfderiv Iₛ Iₛ (TiltedTorus.productRotation Q) (U p) (T.tangentFromModel p x) =
      (TiltedTorus.productRotation Q).mfderivToContinuousLinearEquiv (by simp) (U p)
        (T.tangentFromModel p x)
    exact (DFunLike.congr_fun
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe (TiltedTorus.productRotation Q) (by simp)
        (x := U p)) (T.tangentFromModel p x)).symm

section Plane

variable [Fintype V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
/-- The lower label is the genuine vertex brane and the upper label is the
genuine chosen stage brane, even when both factor types are present. -/
theorem mixedStageRelativeSupport (b : Bool) (s : ChordInterval) :
    u.map (s, edge b) ∈ mixedStageLabels G (if b then some stage else none) := by
  cases b
  · exact u.atLower s
  · exact u.atUpper s

/-- At every finite strip parameter the extending frame sends the actual
analytic boundary restriction to precisely the tangent real form of the
original labelled brane. -/
theorem mixedStageRelativeComplexFrame_map_plane (b : Bool) (s : ℝ) :
    ((mixedStageCompatibleCoreSpatialPlanes G φ axes u T b s).map e.toLinearMap).map
      ((mixedStageRelativeComplexFrame G axes u T e he (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ) =
    mixedStageComplexTangentPlane G φ (if b then some stage else none)
      ⟨u.map (stripParameter s, edge b), mixedStageRelativeSupport G u b (stripParameter s)⟩ := by
  let q := (stripParameter s, edge b)
  let a := if b then some stage else none
  let p : mixedStageLabels G a := ⟨u.map q, mixedStageRelativeSupport G u b (stripParameter s)⟩
  let Br := mixedStageLabelBrane G φ a
  let y : Br.support := ⟨p.val, (mixedStageLabelBrane_support G φ a).symm ▸ p.property⟩
  let C := mixedStageCompatibleCoreSpatialCentreFrame G axes u T q
  let Q := mixedStageCompatibleCoreSpatialPlanes G φ axes u T b s
  let c := sphereProductComplexCoordinateFrame D (u.map q)
  let Φ := mixedStageRelativeComplexFrame G axes u T e he q
  change (Q.map e.toLinearMap).map (Φ.toLinearMap.restrictScalars ℝ) =
    sphereProductBraneComplexTangentPlane Br y
  have hec : (Φ.toLinearMap.restrictScalars ℝ).comp e.toLinearMap = c.toLinearMap.comp C.toLinearMap := by
    apply LinearMap.ext
    intro x
    change Φ (e x) = c (C x)
    rw [show Φ (e x) = c (C (e.symm (e x))) from
      mixedStageRelativeComplexFrame_apply G axes u T e he q (e x), e.symm_apply_apply]
  rw [← Submodule.map_comp, hec, Submodule.map_comp,
    sphereProductBraneComplexTangentPlane_eq_coordinate_map Br (mixedStageLabelBrane_valid G φ a) y]
  congr 1
  have hBr : mixedStageBoundaryBrane G φ stage b = Br := by cases b <;> rfl
  have hp := mixedStageRelativeEdgePoint_eq G axes u b s
  let : IsManifold Br.model ∞ Br.carrier := (mixedStageLabelBrane_valid G φ a).1
  have hι := (mixedStageLabelBrane_valid G φ a).2.1.isEmbedding.injective
  have hmem (x : Fibre) : x ∈ Q ↔ C x ∈ Br.tangent y.property.choose := by
    have h := mixedStageCompatibleCoreSpatialPlanes_mem G φ axes u T b s x
    rw [hBr] at h
    have he := mixedStageRelativeCentreFrame_eq_edge G axes u T b s x
    let At (z : 𝔐) (v : Fibre) : Prop := Br.TangentAt z v
    have hm : Br.TangentAt (mixedStageCompatibleCoreSpatialEdgePoint G axes u b s)
        (mixedStageCompatibleCoreSpatialEdgeFrame G axes u T b s x) ↔ Br.TangentAt (u.map q) (C x) := by
      change At (mixedStageCompatibleCoreSpatialEdgePoint G axes u b s)
        (show Fibre from mixedStageCompatibleCoreSpatialEdgeFrame G axes u T b s x) ↔
        At (u.map q) (show Fibre from C x)
      exact Iff.of_eq (congrArg₂ At (show _ = u.map q from hp) he.symm)
    refine h.trans (hm.trans ?_)
    constructor
    · rintro ⟨r, hr, hx⟩
      have hEq : r = y.property.choose := hι (hr.trans y.property.choose_spec.symm)
      subst r
      change C x ∈ (Br.tangent y.property.choose : Submodule ℝ Fibre).map
        (LinearMap.id : Fibre →ₗ[ℝ] Fibre) at hx
      simpa only [Submodule.map_id] using hx
    · intro hx
      refine ⟨y.property.choose, y.property.choose_spec, ?_⟩
      change C x ∈ (Br.tangent y.property.choose : Submodule ℝ Fibre).map
        (LinearMap.id : Fibre →ₗ[ℝ] Fibre)
      simpa only [Submodule.map_id] using hx
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).1 hx
  · intro hz
    refine ⟨C.symm z, (hmem _).2 ?_, C.apply_symm_apply z⟩
    rwa [C.apply_symm_apply]

end Plane

end JainFirst.Pairwise
