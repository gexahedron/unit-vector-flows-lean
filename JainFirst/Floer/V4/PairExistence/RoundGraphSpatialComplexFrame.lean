module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRoundPrincipal
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Extending complex frames over the original native graph strips

The actual centre frame includes the forward Hamiltonian flow. Its ambient
coordinates are the vertical derivative of the existing smooth spatial tube,
so radial normalization proves continuity in the tangent bundle over the
whole compactified square. The round intertwining identity then gives an
extending complex frame over the original strip, including its nonconstant
Hamiltonian chord ends.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "U" => heightGraphStripStraightenedMap G X Y φ u
local notation "Jmodel" => StripProductTransport.modelStructure (u := U)

/-- The actual centre frame, including forward height flow, is jointly
continuous in the native tangent bundle on the entire compactification. -/
theorem continuous_roundGraphSpatialCentreFrame_totalSpace :
    Continuous (fun z : Square × Fibre ↦
      (⟨u.map z.1, roundGraphSpatialCentreFrame G φ u T z.1 z.2⟩ : TangentBundle Iₛ P)) := by
  have hD : Continuous (fun z : Square × Fibre ↦
      fiberDerivative (roundGraphSpatialAmbient G φ u)
        (roundGraphSpatialFeatures G φ u T z.1, 0) z.2) :=
    ((contDiff_roundGraphSpatialVertical G φ u).continuous.comp
      (((roundGraphSpatialFeatures G φ u T).continuous.comp continuous_fst).prodMk
        continuous_const)).clm_apply continuous_snd
  let H (z : Square × Fibre) : TangentBundle 𝓘(ℝ, Ambient) Ambient :=
    ⟨sphereProductInclusion D (u.map z.1),
      mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (u.map z.1)
        (roundGraphSpatialCentreFrame G φ u T z.1 z.2)⟩
  have hH : Continuous H := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Ambient)).symm.continuous.comp
      (((sphereProductInclusion_contMDiff D).continuous.comp
        (u.map.continuous.comp continuous_fst)).prodMk
          (hD.congr fun z ↦ roundGraphSpatialVertical_eq_centreFrame G φ u T z.1 z.2))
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
      (roundGraphSpatialCentreFrame G φ u T z.1 z.2)

variable (e : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → ℂ))
  (he : ∀ x, e (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ u) x) = Complex.I • e x)

private def spatialComplexFrameReal (q : Square) : (D → ℂ) ≃L[ℝ] (D → ℂ) :=
  e.symm.trans ((roundGraphSpatialCentreFrame G φ u T q).trans
    (sphereProductComplexCoordinateFrame D (u.map q)))

include he in
private theorem spatialComplexFrameReal_intertwines (q : Square) (x : D → ℂ) :
    spatialComplexFrameReal G φ u T e q (Complex.I • x) =
      Complex.I • spatialComplexFrameReal G φ u T e q x := by
  have hInv : e.symm (Complex.I • x) = Jmodel (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  change sphereProductComplexCoordinateFrame D (u.map q)
    (roundGraphSpatialCentreFrame G φ u T q (e.symm (Complex.I • x))) = _
  rw [hInv, roundGraphSpatialCentreFrame_intertwines_round,
    sphereProductComplexCoordinateFrame_intertwines]
  rfl

/-- The extending complex frame of the original strip, with the forward
Hamiltonian-flow derivative retained. -/
def roundGraphSpatialComplexFrame (q : Square) : (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  (LinearEquiv.ofBijective
    ((spatialComplexFrameReal G φ u T e q).toLinearMap.complexOfMapISmul
      (spatialComplexFrameReal_intertwines G φ u T e he q))
    (by
      rw [LinearMap.coe_complexOfMapISmul]
      exact (spatialComplexFrameReal G φ u T e q).bijective)).toContinuousLinearEquiv

/-- Its value is the literal native centre frame in the fixed ambient complex
coordinates. -/
theorem roundGraphSpatialComplexFrame_apply (q : Square) (x : D → ℂ) :
    roundGraphSpatialComplexFrame G φ u T e he q x =
      sphereProductComplexCoordinateFrame D (u.map q)
        (roundGraphSpatialCentreFrame G φ u T q (e.symm x)) := by
  unfold roundGraphSpatialComplexFrame
  change ((spatialComplexFrameReal G φ u T e q).toLinearMap.complexOfMapISmul
    (spatialComplexFrameReal_intertwines G φ u T e he q)) x = _
  rw [LinearMap.coe_complexOfMapISmul]
  rfl

/-- The complex frame is continuous in the actual common ambient tangent
core, including both Hamiltonian chord faces. -/
theorem continuous_roundGraphSpatialComplexFrame_totalSpace :
    Continuous (fun z : Square × (D → ℂ) ↦
      (⟨u.map z.1, roundGraphSpatialComplexFrame G φ u T e he z.1 z.2⟩ :
        (sphereProductComplexTangentCore D).TotalSpace)) := by
  let g : C(Square × (D → ℂ), P) :=
    ⟨fun z ↦ u.map z.1, u.map.continuous.comp continuous_fst⟩
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩ g
    (fun z ↦ roundGraphSpatialComplexFrame G φ u T e he z.1 z.2)).2
  have hT := (continuous_roundGraphSpatialCentreFrame_totalSpace G φ u T).comp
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
  rw [roundGraphSpatialComplexFrame_apply, sphereProductComplexCoordinateFrame_apply]
  rfl

end JainFirst.Floer.V4
