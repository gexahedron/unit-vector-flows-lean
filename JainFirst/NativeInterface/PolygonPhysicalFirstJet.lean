module

public import JainFirst.NativeInterface.PolygonInteriorLinearization
public import JainFirst.NativeInterface.PolygonSourceInterior

/-! The true weak source jet in moving physical coordinates gives the same
principal equation as the two original transported cylindrical directions. -/

public noncomputable section

open Complex Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {d e : Domain n} {S : SobolevData}

/-- The two native derivative slots are precisely the physical residual in
the pushed first source direction. This equality applies to any first jet. -/
theorem polygonTubePrincipal_physicalJet (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    {w : ℂ} (hw : w ∈ Floer.openDisc) (J : V →L[ℝ] V) (ξ : V) (D : ℂ →L[ℝ] V) :
    let a := polygonSourceDirection S d τ w
    let D' := D.comp (fderiv ℝ σ (τ w))
    polygonTubePrincipal (polygonPartnerCoordinates S d e τ σ w) J
      (ξ, D (S.first w), D (S.second w)) = D' (Complex.I * a) - J (D' a) := by
  dsimp only
  have hwd := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hτw := mapsTo_polygonTransport_openDisc hτ hσ hMaps hMapsInv hInv hInvInv hw
  have hN : e.surface ∈ 𝓝 (τ w) := mem_of_superset (Metric.isOpen_ball.mem_nhds hτw)
    (DiscBoundaryExpansion.openDisc_subset_surface e)
  have hLong := DFunLike.congr_fun (fderivWithin_polygonTransport_leftInverse hτ hσ hMaps hInv hwd)
    (S.first w)
  have hlong : fderiv ℝ σ (τ w) (polygonSourceDirection S d τ w) = S.first w := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, polygonSourceDirection,
      fderivWithin_of_mem_nhds hN] using hLong
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hlong,
    ← fderivWithin_of_mem_nhds hN, linear_apply_polygonPartnerCoordinates hS τ σ hwd D,
    polygonTubePrincipal_apply]
  abel

/-- The actual physical push-forward and inverse source slots are compatible
with evaluation of an arbitrary source-dependent derivative field. -/
theorem polygonTransportedJet_at_source {τ σ : ℂ → ℂ} (hInv : LeftInvOn σ τ d.surface)
    {w : ℂ} (hw : w ∈ d.surface) (D : ℂ → ℂ →L[ℝ] V) :
    (fun z ↦ (D (σ z)).comp (fderiv ℝ σ z)) (τ w) = (D w).comp (fderiv ℝ σ (τ w)) := by
  dsimp only
  rw [hInv hw]

end JainFirst.NativeInterface
