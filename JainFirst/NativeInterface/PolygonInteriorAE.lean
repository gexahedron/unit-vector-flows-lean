module

public import JainFirst.NativeInterface.PolygonSourceInterior
public import TauCeti.MeasureTheory.Function.Jacobian
public import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Data.Rat.Cast.Order

/-! Almost-everywhere identities on the physical polygon interior can be
checked in relatively compact windows and moved by the actual source transport. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

/-- Testing on all compactly contained concentric disc windows determines
an almost-everywhere identity throughout the actual disc interior. -/
theorem polygonOpenDisc_ae_of_ball_windows {P : ℂ → Prop}
    (h : ∀ r : ℝ, r < 1 → ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball 0 r), P w) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc, P w := by
  let R := {r : ℚ // (r : ℝ) < 1}
  let U (r : R) : Set ℂ := ball 0 (r.val : ℝ)
  have he : Floer.openDisc = ⋃ r : R, U r := by
    ext w
    constructor
    · intro hw
      obtain ⟨q, hq, hr⟩ := exists_rat_btwn (mem_ball.1 hw)
      exact mem_iUnion.2 ⟨⟨q, hr⟩, mem_ball.2 hq⟩
    · rintro hw
      obtain ⟨q, hq⟩ := mem_iUnion.1 hw
      exact ball_subset_ball q.property.le hq
  rw [he, ae_restrict_iUnion_iff]
  exact fun r ↦ h r.val r.property

variable {n : ℕ} {d e : Domain n} {τ σ : ℂ → ℂ}

/-- The actual smooth inverse source coordinates preserve almost-everywhere
identities in the interiors of the marked discs. -/
theorem ae_comp_polygonTransport_openDisc
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    {P : ℂ → Prop} (h : ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc, P w) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc, P (τ w) := by
  apply polygonOpenDisc_ae_of_ball_windows
  intro r hr
  have hSub := DiscBoundaryExpansion.openDisc_subset_surface d
  have hK : closedBall (0 : ℂ) r ⊆ Floer.openDisc := closedBall_subset_ball hr
  have hB := ball_subset_closedBall.trans hK
  have hC : ContDiffOn ℝ 1 τ Floer.openDisc := (hτ.of_le (by simp)).mono hSub
  have hD (w : ℂ) (hw : w ∈ Floer.openDisc) : (fderiv ℝ τ w).det ≠ 0 :=
    fderiv_polygonTransport_det_ne_zero hτ hσ hMaps hMapsInv hInv hInvInv hw
  obtain ⟨c, _, hc, hcBound, _⟩ := exists_det_bounds_of_isCompact isOpen_ball hC
    (isCompact_closedBall (0 : ℂ) r) hK (fun w hw ↦ hD w (hK hw))
  have hT := mapsTo_polygonTransport_openDisc hτ hσ hMaps hMapsInv hInv hInvInv
  have hMap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure ℂ) isOpen_ball
    ((hC.differentiableOn one_ne_zero).mono hB) (hInv.injOn.mono (hB.trans hSub))
    (hT.mono_left hB) hc (fun w hw ↦ hcBound w (ball_subset_closedBall hw))
  exact ae_comp_of_map_absolutelyContinuous
    ((hC.continuousOn.mono hB).aemeasurable isOpen_ball.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul hMap) h

end JainFirst.NativeInterface
