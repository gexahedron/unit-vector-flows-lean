module

public import JainFirst.NativeInterface.PolygonTransportedWeakCR
public import JainFirst.CompactnessG3bBootstrap
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Interior elliptic regularity on the moving physical polygon for the
literal completed displacement and its genuine tube map. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d e : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- Local elliptic regularity for the true moving polygon equation. The
smooth native coefficients need only exist in an open neighborhood of the
actual solution graph. -/
theorem transportedValue_smooth_interior_of_residual (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    (hp : 2 < p) (v : PolygonW1p S d F p) (J : ℂ → V → V →L[ℝ] V) (R : ℂ → V → V)
    {W : Set (ℂ × V)} (hW : IsOpen W) (hSource : MapsTo Prod.fst W Floer.openDisc)
    (hJ : ContDiffOn ℝ ∞ (uncurry J) W) (hR : ContDiffOn ℝ ∞ (uncurry R) W)
    (hGraph : ∀ z ∈ Floer.openDisc, (z, T.valueAt v (σ z)) ∈ W)
    (hJ2 : ∀ z ∈ Floer.openDisc, J z (T.valueAt v (σ z)) * J z (T.valueAt v (σ z)) = -1)
    (hEq : ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc,
      let ξ := T.valueAt v w
      let D := (polygonEuclideanJetCoefficient S w (v.val w)).2
      polygonTubePrincipal (polygonPartnerCoordinates S d e τ σ w) (J (τ w) ξ)
        (ξ, D (S.first w), D (S.second w)) + R (τ w) ξ = 0) :
    ContDiffOn ℝ ∞ (T.valueAt v ∘ σ) Floer.openDisc ∧
    ContDiffOn ℝ ∞ (T.valueAt v) Floer.openDisc ∧
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map v ∘ σ) Floer.openDisc := by
  let Ω : Opens ℂ := ⟨Floer.openDisc, isOpen_ball⟩
  let a (z : ℂ) := polygonSourceDirection S d τ (σ z)
  let C (q : ℂ × V) := polygonPhysicalCRFactor (a q.1) (J q.1 q.2)
  let RHS (z : ℂ) (ξ : V) := -((C (z, ξ)).inverse (R z ξ))
  have hDir : ContDiffOn ℝ ∞ (polygonSourceDirection S d τ) d.surface :=
    (hτ.fderivWithin d.uniqueDiffOn_surface (by simp)).clm_apply hS.1
  have ha : ContDiffOn ℝ ∞ a Floer.openDisc :=
    hDir.comp (hσ.mono (DiscBoundaryExpansion.openDisc_subset_surface e))
      (hMapsInv.mono_left (DiscBoundaryExpansion.openDisc_subset_surface e))
  have hC : ContDiffOn ℝ ∞ C W :=
    contDiff_polygonPhysicalCRFactor.comp_contDiffOn ((ha.comp contDiffOn_fst hSource).prodMk hJ)
  let U : Set (ℂ × V) := W ∩ C ⁻¹' {D | D.IsInvertible}
  have hU : IsOpen U := hC.continuousOn.isOpen_inter_preimage hW
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hIn : ∀ z ∈ Floer.openDisc, (z, T.valueAt v (σ z)) ∈ U := by
    intro z hz
    have hwd := hMapsInv (DiscBoundaryExpansion.openDisc_subset_surface e hz)
    exact ⟨hGraph z hz, polygonPhysicalCRFactor_isInvertible
      (polygonSourceDirection_ne_zero hS hτ hσ hMaps hInv hwd) (hJ2 z hz)⟩
  have hRHS : ContDiffOn ℝ ∞ (uncurry RHS) U :=
    (((hC.mono inter_subset_left).clm_inverse (fun _ hq ↦ hq.2)).clm_apply
      (hR.mono inter_subset_left)).neg
  have hWeak := T.transportedValue_isWeakCauchyRiemannOn_openDisc hS hτ hσ hMaps hMapsInv hInv hInvInv
    v J R hJ2 hEq
  have hJae : ∀ᵐ z ∂(volume : Measure ℂ).restrict Floer.openDisc,
      J z ((T.valueAt v ∘ σ) z) * J z ((T.valueAt v ∘ σ) z) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact hJ2 z hz
  have hc : ContDiffOn ℝ ∞ (T.valueAt v ∘ σ) Floer.openDisc :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (Ω := Ω) hp hU (hJ.mono inter_subset_left)
      hRHS hIn hJae hWeak
  have hpre := mapsTo_polygonTransport_openDisc hτ hσ hMaps hMapsInv hInv hInvInv
  have href : ContDiffOn ℝ ∞ (T.valueAt v) Floer.openDisc :=
    (hc.comp (hτ.mono (DiscBoundaryExpansion.openDisc_subset_surface d)) hpre).congr
      (fun z hz ↦ congrArg (T.valueAt v) (hInv (DiscBoundaryExpansion.openDisc_subset_surface d hz)).symm)
  refine ⟨hc, href, ?_⟩
  exact T.tube_smooth.comp
    ((hσ.mono (DiscBoundaryExpansion.openDisc_subset_surface e)).prodMk hc).contMDiffOn
    (fun z hz ↦ ⟨hMapsInv (DiscBoundaryExpansion.openDisc_subset_surface e hz), mem_univ _⟩)

end JainFirst.NativeInterface.PolygonValueTube
