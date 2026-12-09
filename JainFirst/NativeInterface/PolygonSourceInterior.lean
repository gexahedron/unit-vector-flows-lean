module

public import JainFirst.NativeInterface.PolygonCylindricalResidual
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Determinant

/-! The given inverse transports identify the actual open disc interiors and
have invertible derivative. These are the source coordinates used for the
weak equation at a moving polygon domain. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {n : ℕ} {d e : Domain n} {τ σ : ℂ → ℂ}

theorem interior_polygonSurface (d : Domain n) : interior d.surface = Floer.openDisc := by
  apply subset_antisymm
  · calc
      _ ⊆ interior Floer.closedDisc := interior_mono (show d.surface ⊆ Floer.closedDisc from fun _ hw ↦ hw.1)
      _ = _ := interior_closedBall (0 : ℂ) one_ne_zero
  · exact interior_maximal (DiscBoundaryExpansion.openDisc_subset_surface d) isOpen_ball

theorem fderivWithin_polygonTransport_isInvertible
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    {w : ℂ} (hw : w ∈ d.surface) : (fderivWithin ℝ τ d.surface w).IsInvertible := by
  have hl := fderivWithin_polygonTransport_leftInverse hτ hσ hMaps hInv hw
  have hr := fderivWithin_polygonTransport_leftInverse hσ hτ hMapsInv hInvInv (hMaps hw)
  rw [hInv hw] at hr
  exact ContinuousLinearMap.IsInvertible.of_inverse hr hl

/-- A smooth inverse source transport maps physical interior to physical interior. -/
theorem mapsTo_polygonTransport_openDisc
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface) :
    MapsTo τ Floer.openDisc Floer.openDisc := by
  intro w hw
  have hwd := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hn : d.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  obtain ⟨A, hA⟩ := fderivWithin_polygonTransport_isInvertible hτ hσ hMaps hMapsInv hInv hInvInv hwd
  have hf : ContDiffAt ℝ ∞ τ w := (hτ w hwd).contDiffAt hn
  have hda : HasFDerivAt τ A.toContinuousLinearMap w := by
    rw [hA, fderivWithin_of_mem_nhds hn]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt hda (by simp)
  have hne : e.surface ∈ 𝓝 (τ w) := by
    rw [← hs.map_nhds_eq_of_equiv]
    exact mem_map.2 (mem_of_superset hn hMaps)
  rw [← interior_polygonSurface e]
  exact mem_interior_iff_mem_nhds.2 hne

theorem fderiv_polygonTransport_det_ne_zero
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    {w : ℂ} (hw : w ∈ Floer.openDisc) : (fderiv ℝ τ w).det ≠ 0 := by
  have hn : d.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  obtain ⟨A, hA⟩ := fderivWithin_polygonTransport_isInvertible hτ hσ hMaps hMapsInv hInv hInvInv
    (DiscBoundaryExpansion.openDisc_subset_surface d hw)
  rw [← fderivWithin_of_mem_nhds hn, ← hA]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

end JainFirst.NativeInterface
