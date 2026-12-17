module

public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
import all JainFirst.SphereProductMaslovSections

/-!
# Round complex and area readout in the actual finite rotations

The very sphere rotations used by the certified zero-H weighted frame
intertwine the actual round structure and preserve its area. These
statements concern the native round determinant model, not the possibly
time-dependent almost complex perturbation in the strip equation.
-/

public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "mid" => stripTransportMidpoint
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iₛ" => 𝓡 2

/-- The actual one-sphere real derivative of the fixed stereographic
diffeomorphism used by the full determinant bundle. -/
def mixedStageCobordismRelativeSphereCoordinateFrame (p : UnitSphere) : R² ≃L[ℝ] ℂ :=
  (TiltedTorus.sphereCoordinates.symm.mfderivToContinuousLinearEquiv (by simp) p).trans
    (tangentSpaceCastModel Iℝ (TiltedTorus.sphereCoordinates.symm p))

theorem mixedStageCobordismRelativeSphereCoordinateFrame_apply (p : UnitSphere) (x : R²) :
    mixedStageCobordismRelativeSphereCoordinateFrame p x =
      (mfderiv Iₛ Iℝ TiltedTorus.sphereCoordinates.symm p x : ℂ) :=
  DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) x

theorem mixedStageCobordismRelativeSphereCoordinateFrame_intertwines (p : UnitSphere)
    (x : R²) :
    mixedStageCobordismRelativeSphereCoordinateFrame p
      (TiltedTorus.sphereStructure.toEndomorphism p x) =
        Complex.I • mixedStageCobordismRelativeSphereCoordinateFrame p x := by
  rw [mixedStageCobordismRelativeSphereCoordinateFrame_apply,
    mixedStageCobordismRelativeSphereCoordinateFrame_apply]
  exact (SmoothAlmostComplexStructure.mfderiv_pullback_apply
    TiltedTorus.sphereCoordinates.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) p x).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _)

/-- The selected quantitative sphere frame, with its finite transport retained. -/
def mixedStageCobordismRelativeCertifiedSphereFrame (u : C(Square, UnitSphere))
    (T : SphereStripTransport u) :
    CobordismFixedBoundaryAmbientFrame cobordismFixedBoundary_sphereInclusion u :=
  fixedBoundary_certFrameSphere u T

/-- The selected quantitative spherical-product frame with its transport retained. -/
def mixedStageCobordismRelativeCertifiedSphereProductFrame {D : Type} [Fintype D]
    (u : C(Square, D → UnitSphere)) (T : StripProductTransport u) :
    CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u :=
  fixedBoundary_certFrameSphereProduct u T

theorem mixedStageCobordismRelativeCertifiedSphereProductFrame_apply {D : Type} [Fintype D]
    (u : C(Square, D → UnitSphere)) (T : StripProductTransport u) (q : Square) (x : D → R²) :
    (mixedStageCobordismRelativeCertifiedSphereProductFrame u T).frame q x = T.tangentFromModel q x := by
  unfold mixedStageCobordismRelativeCertifiedSphereProductFrame
  rfl

variable (u : C(Square, UnitSphere)) (T : SphereStripTransport u)
local notation "base" => (u (mid, mid))
local notation "F" => mixedStageCobordismRelativeCertifiedSphereFrame u T

/-- The exact special orthogonal matrix from the selected transport. -/
def mixedStageCobordismRelativeCertifiedRotation (q : Square) : SO₃ :=
  ⟨T.matrix q, T.orthogonal q⟩

private theorem certifiedRotation_base (q : Square) :
    TiltedTorus.sphereRotation (mixedStageCobordismRelativeCertifiedRotation u T q) base = u q := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [TiltedTorus.sphereRotation_coordinates]
  exact T.transport q

/-- The readout is the exact derivative of the certified rotation, rather
than an abstract frame at the same endpoint. -/
theorem mixedStageCobordismRelativeCertifiedSphereFrame_apply (q : Square) (x : R²) :
    (F).frame q x =
      (mfderiv Iₛ Iₛ (TiltedTorus.sphereRotation (mixedStageCobordismRelativeCertifiedRotation u T q)) base x : R²) := by
  change (((tangentSpaceCastModel Iₛ base).symm.trans
      ((TiltedTorus.sphereRotation (mixedStageCobordismRelativeCertifiedRotation u T q)).mfderivToContinuousLinearEquiv
        (by simp) base)).trans
      (tangentSpaceCast Iₛ ((TiltedTorus.sphereRotation (mixedStageCobordismRelativeCertifiedRotation u T q)) base) (u q))) x = _
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) x

/-- The simultaneous genuine round structure survives the exact real
centre differential on this sphere factor. -/
theorem mixedStageCobordismRelativeCertifiedSphereFrame_intertwines (q : Square) (x : R²) :
    (F).frame q (TiltedTorus.sphereStructure.toEndomorphism base x) =
      TiltedTorus.sphereStructure.toEndomorphism (u q) ((F).frame q x) := by
  let R := TiltedTorus.sphereRotation (mixedStageCobordismRelativeCertifiedRotation u T q)
  have hc := ((SmoothAlmostComplexStructure.eq_pullback_iff R TiltedTorus.sphereStructure).1
    (TiltedTorus.pullback_sphereRotation_structure (mixedStageCobordismRelativeCertifiedRotation u T q)).symm) base x
  rw [mixedStageCobordismRelativeCertifiedSphereFrame_apply,
    mixedStageCobordismRelativeCertifiedSphereFrame_apply]
  have h := congrArg (fun y : UnitSphere ↦
    (TiltedTorus.sphereStructure.toEndomorphism y
      (show R² from mfderiv Iₛ Iₛ R base x) : R²)) (certifiedRotation_base u T q)
  exact hc.trans h

/-- The coordinate readout intertwines ordinary multiplication by i in
the fixed spherical tangent model at the common midpoint. -/
theorem mixedStageCobordismRelativeCertifiedSphereFrame_readout (q : Square) (z : ℂ) :
    mixedStageCobordismRelativeSphereCoordinateFrame (u q)
      ((F).frame q ((mixedStageCobordismRelativeSphereCoordinateFrame base).symm (Complex.I • z))) =
    Complex.I • mixedStageCobordismRelativeSphereCoordinateFrame (u q)
      ((F).frame q ((mixedStageCobordismRelativeSphereCoordinateFrame base).symm z)) := by
  let e := mixedStageCobordismRelativeSphereCoordinateFrame base
  have he : e.symm (Complex.I • z) = TiltedTorus.sphereStructure.toEndomorphism base (e.symm z) := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h := mixedStageCobordismRelativeSphereCoordinateFrame_intertwines base (e.symm z)
    change e (TiltedTorus.sphereStructure.toEndomorphism base (e.symm z)) = Complex.I • e (e.symm z) at h
    rw [h, e.apply_symm_apply]
  change mixedStageCobordismRelativeSphereCoordinateFrame (u q)
    ((F).frame q (e.symm (Complex.I • z))) = _
  rw [he, mixedStageCobordismRelativeCertifiedSphereFrame_intertwines,
    mixedStageCobordismRelativeSphereCoordinateFrame_intertwines]

/-- On this literal sphere factor, the real centre derivatives pull the
smooth area form back to its single value at the fixed origin. -/
theorem mixedStageCobordismRelativeCertifiedSphereFrame_area (q : Square) (x y : R²) :
    sphereAreaForm.eval₂ (u q) ((F).frame q x) ((F).frame q y) = sphereAreaForm.eval₂ base x y := by
  let R := TiltedTorus.sphereRotation (mixedStageCobordismRelativeCertifiedRotation u T q)
  rw [mixedStageCobordismRelativeCertifiedSphereFrame_apply,
    mixedStageCobordismRelativeCertifiedSphereFrame_apply]
  have hb : R base = u q := certifiedRotation_base u T q
  have hm : SmoothForm.mpullback R R.contMDiff sphereAreaForm = sphereAreaForm := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    exact TiltedTorus.mpullback_sphereRotation_area (mixedStageCobordismRelativeCertifiedRotation u T q)
  rw [← hb, ← SmoothForm.eval₂_mpullback R R.contMDiff, hm]

end JainFirst.Pairwise
