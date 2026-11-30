module

public import JainFirst.NativeInterface.PolygonPhysicalWeakCoefficients
public import JainFirst.NativeInterface.PolygonCylindricalResidual
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.NativeInterface.PolygonCylindricalResidual

/-! The fixed-source and moving-source chart transports put the same
nonzero cylindrical direction into the weak physical equation. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d e : Domain n} {S : SobolevData} {τ σ : ℂ → ℂ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem contDiffOn_polygonPhysicalWeakRHS_of_transport {U : Set (ℂ × V)}
    (hS : S.Valid d) (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hU : MapsTo Prod.fst U e.surface)
    {J : ℂ → V → V →L[ℝ] V} {R : ℂ → V → V}
    (hJ : ContDiffOn ℝ ∞ (uncurry J) U) (hR : ContDiffOn ℝ ∞ (uncurry R) U)
    (hSq : ∀ q ∈ U, J q.1 q.2 * J q.1 q.2 = -1) :
    ContDiffOn ℝ ∞
      (fun q : ℂ × V ↦ -((polygonPhysicalCRFactor (polygonSourceDirection S d τ (σ q.1))
        (J q.1 q.2)).inverse (R q.1 q.2))) U := by
  let a (z : ℂ) := polygonSourceDirection S d τ (σ z)
  have hD : ContDiffOn ℝ ∞ (polygonSourceDirection S d τ) d.surface :=
    (hτ.fderivWithin d.uniqueDiffOn_surface (by simp)).clm_apply hS.1
  have ha : ContDiffOn ℝ ∞ a e.surface := hD.comp hσ hMapsInv
  have h₀ (q : ℂ × V) (hq : q ∈ U) : a q.1 ≠ 0 :=
    polygonSourceDirection_ne_zero hS hτ hσ hMaps hInv (hMapsInv (hU hq))
  exact contDiffOn_polygonPhysicalWeakRHS (ha.comp contDiffOn_fst hU) hJ hR h₀ hSq

end JainFirst.NativeInterface
