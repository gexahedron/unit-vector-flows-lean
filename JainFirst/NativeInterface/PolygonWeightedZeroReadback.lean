module

public import JainFirst.NativeInterface.PolygonMeasureDensity
public import JainFirst.NativeInterface.PolygonCylindricalResidual
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A continuous representative of the actual weighted equation upgrades a
completed zero to the native equation at every interior point. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n} {S : SobolevData}

/-- Positivity of the actual cylindrical density and weight recovers the
native equation from a continuous framed residual that vanishes a.e. -/
theorem perturbedCR_of_weightedResidual_ae_zero (hS : S.Valid d)
    (Q : Perturbation (form := form) e) (u : ℂ → M)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hInv : LeftInvOn σ τ d.surface)
    (hOnto : SurjOn τ Floer.openDisc Floer.openDisc)
    (frame : ∀ w, TangentSpace I (u (τ w)) ≃L[ℝ] E)
    (R : ℂ → E) (hR : ContinuousOn R Floer.openDisc)
    (hExact : EqOn R (fun w ↦ S.weight w • frame w (cylindricalPolygonResidual S d Q τ u w))
      Floer.openDisc)
    (hZero : R =ᵐ[S.measure] 0) :
    PerturbedCR Q u := by
  have hLebesgue := (polygonVolume_absolutelyContinuous hS).ae_eq hZero
  have hOn : EqOn R 0 Floer.openDisc :=
    Measure.eqOn_open_of_ae_eq hLebesgue isOpen_ball hR continuousOn_const
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hOnto hz
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hW : S.weight w ≠ 0 := (hS.2.2.2.2.2 w hwS).1.ne'
  have hf : S.weight w • frame w (cylindricalPolygonResidual S d Q τ u w) = 0 :=
    (hExact hw).symm.trans (hOn hw)
  have hv : frame w (cylindricalPolygonResidual S d Q τ u w) = 0 :=
    (smul_eq_zero.mp hf).resolve_left hW
  have hc : cylindricalPolygonResidual S d Q τ u w = 0 :=
    (frame w).injective (hv.trans (map_zero (frame w)).symm)
  exact (cylindricalPolygonResidual_eq_zero_iff hS Q u hτ hσ hMaps hInv hwS).1 hc

end JainFirst.NativeInterface
