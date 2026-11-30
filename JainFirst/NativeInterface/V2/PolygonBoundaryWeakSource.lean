module

public import JainFirst.NativeInterface.V2.PolygonBoundarySource
public import JainFirst.NativeInterface.PolygonConformalWeakEquation
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.MeasureTheory.Function.Jacobian

/-! The weak physical polygon equation pulled back along its true Cayley
coordinate at a labelled side. The closed half-disc controls the jets up to
the boundary, and the actual nonzero Jacobian preserves almost-everywhere
identities in its interior. -/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open JainFirst.Floer DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {n : ℕ} (d : Domain (n + 1))

theorem contDiffAt_fromOutputHalfPlane_of_ne {z : ℂ} (hz : z + Complex.I ≠ 0) :
    ContDiffAt ℝ ∞ (fromOutputHalfPlane d) z := by
  have he : fromOutputHalfPlane d = fun w : ℂ ↦ d.puncture 0 * cayley w := by
    funext w
    exact outputFrame_invFun_eq d (cayley w)
  rw [he]
  exact contDiffAt_const.mul (contDiffAt_cayley hz)

theorem fderiv_fromOutputHalfPlane_det_ne_zero {z : ℂ} (hz : z + Complex.I ≠ 0) :
    (fderiv ℝ (fromOutputHalfPlane d) z).det ≠ 0 := by
  intro he
  have hi : Injective (fderiv ℝ (fromOutputHalfPlane d) z) := by
    intro a b hab
    rw [fderiv_fromOutputHalfPlane_apply d hz, fderiv_fromOutputHalfPlane_apply d hz] at hab
    exact mul_left_cancel₀ (fromOutputHalfPlane_deriv_ne_zero d hz) hab
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) (LinearMap.ker_eq_bot.mpr hi)

theorem contDiffOn_deriv_fromOutputHalfPlane {N : Set ℂ}
    (hN : ∀ z ∈ N, z + Complex.I ≠ 0) :
    ContDiffOn ℝ ∞ (deriv (fromOutputHalfPlane d)) N := by
  let f (z : ℂ) := d.puncture 0 * (2 * Complex.I / (z + Complex.I)^2)
  have hf : ContDiffOn ℝ ∞ f N := by
    intro z hz
    have h₁ : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : ℂ) * Complex.I) z := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun w : ℂ ↦ (w + Complex.I)^2) z := by fun_prop
    have h₃ := h₁.div h₂ (pow_ne_zero 2 (hN z hz))
    exact ((analyticAt_const.mul h₃).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  exact hf.congr fun z hz ↦ (hasDerivAt_fromOutputHalfPlane d (hN z hz)).deriv

/-- Pull back the actual closed-surface weak equation to a chosen smaller
half-disc of the holomorphic boundary coordinate. -/
theorem weakCauchyRiemannOn_comp_polygonBoundary
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ≥0∞} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
    (hu : IsWeakCauchyRiemannOn p d.surface J η u)
    (hJ : ∀ w ∈ d.surface, J w (u w) * J w (u w) = -1)
    {N : Set ℂ} (hN : IsOpen N) (hPole : ∀ z ∈ N, z + Complex.I ≠ 0)
    {r : ℝ} {ρ : ℝ} (hρ : closedBall (r : ℂ) ρ ⊆ N)
    (hMaps : MapsTo (fromOutputHalfPlane d)
      (ball (r : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im}) d.surface) :
    IsWeakCauchyRiemannOn p (ball (r : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im})
      (fun z v ↦ J (fromOutputHalfPlane d z) v)
      (fun z v ↦ crDirectionChange (J (fromOutputHalfPlane d z) v).toLinearMap
        (deriv (fromOutputHalfPlane d) z) (η (fromOutputHalfPlane d z) v))
      (u ∘ fromOutputHalfPlane d) := by
  let Φ := fromOutputHalfPlane d
  let K : Set ℂ := ball (r : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im}
  have hKN : K ⊆ N := inter_subset_left.trans (ball_subset_closedBall.trans hρ)
  have hΦ : ContDiffOn ℝ 1 Φ N := fun z hz ↦
    ((contDiffAt_fromOutputHalfPlane_of_ne d (hPole z hz)).of_le (by simp)).contDiffWithinAt
  have hInj : InjOn Φ K :=
    (show LeftInvOn (outputHalfPlaneCoordinate d) Φ K from
      fun _ hz ↦ fromOutputHalfPlane_right d hz.2).injOn
  have hD (z : ℂ) (hz : z ∈ N) : (fderiv ℝ Φ z).det ≠ 0 :=
    fderiv_fromOutputHalfPlane_det_ne_zero d (hPole z hz)
  have hInter : MapsTo Φ (interior K) (interior d.surface) := by
    rw [interior_inter_setOf_im_nonneg isOpen_ball, interior_polygonSurface d]
    exact fun z hz ↦ fromOutputHalfPlane_mem_openDisc d hz.2
  obtain ⟨c, _, hc, hLower, _⟩ := exists_det_bounds_of_isCompact hN hΦ
    (isCompact_closedBall (r : ℂ) ρ) hρ (fun z hz ↦ hD z (hρ hz))
  have hi := interior_subset.trans hKN
  have hMap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure ℂ) isOpen_interior
    ((hΦ.differentiableOn one_ne_zero).mono hi) (hInj.mono interior_subset) hInter hc
    (fun z hz ↦ hLower z (ball_subset_closedBall (interior_subset hz).1))
  exact weakCauchyRiemannOn_comp_conformal_closedWindow hu hJ hN hKN hΦ hInj
    (fun z hz ↦ hD z (hKN hz)) hMaps hInter (Measure.absolutelyContinuous_of_le_smul hMap)
    (deriv Φ) (fun z hz ↦ fderiv_fromOutputHalfPlane_apply d (hPole z (hKN hz)))

end JainFirst.NativeInterface.V2.MarkedAffineSplice
