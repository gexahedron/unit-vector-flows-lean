module

public import JainFirst.NativeInterface.PolygonTransportedWeakJet
public import JainFirst.NativeInterface.PolygonPhysicalCRFactor
public import JainFirst.NativeInterface.PolygonInteriorAE
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak

/-! The weak equation in the original cylindrical slots becomes the true
quasilinear Cauchy–Riemann equation in the moving physical source. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] {n : ℕ} {d e : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- A completed displacement satisfying the actual two-slot residual has
the ordinary nonlinear weak equation in its moving physical coordinates. -/
theorem transportedValue_isWeakCauchyRiemannOn_openDisc (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    (v : PolygonW1p S d F p) (J : ℂ → V → V →L[ℝ] V) (R : ℂ → V → V)
    (hJ2 : ∀ z ∈ Floer.openDisc, J z (T.valueAt v (σ z)) * J z (T.valueAt v (σ z)) = -1)
    (hEq : ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc,
      let ξ := T.valueAt v w
      let D := (polygonEuclideanJetCoefficient S w (v.val w)).2
      polygonTubePrincipal (polygonPartnerCoordinates S d e τ σ w) (J (τ w) ξ)
        (ξ, D (S.first w), D (S.second w)) + R (τ w) ξ = 0) :
    IsWeakCauchyRiemannOn p Floer.openDisc J
      (fun z ξ ↦ -((polygonPhysicalCRFactor (polygonSourceDirection S d τ (σ z)) (J z ξ)).inverse (R z ξ)))
      (T.valueAt v ∘ σ) := by
  let Ω : Opens ℂ := ⟨Floer.openDisc, isOpen_ball⟩
  change IsWeakCauchyRiemannOn p (Ω : Set ℂ) J _ _
  apply isWeakCauchyRiemannOn_iff_of_isOpen.2
  obtain ⟨hc, hv, hW, hD⟩ := T.transportedValue_openDisc_weakJet hS hτ hσ hMaps hMapsInv hInv hInvInv v
  refine ⟨hc, hv, _, hW, hD, ?_⟩
  have hP := ae_comp_polygonTransport_openDisc hσ hτ hMapsInv hMaps hInvInv hInv hEq
  filter_upwards [hP, ae_restrict_mem Ω.isOpen.measurableSet] with z hzEq hz
  have hzd : z ∈ e.surface := DiscBoundaryExpansion.openDisc_subset_surface e hz
  have hs := mapsTo_polygonTransport_openDisc hσ hτ hMapsInv hMaps hInvInv hInv hz
  have hEqZ : τ (σ z) = z := hInvInv hzd
  let ξ := T.valueAt v (σ z)
  let D₀ := (polygonEuclideanJetCoefficient S (σ z) (v.val (σ z))).2
  let D := D₀.comp (fderiv ℝ σ z)
  let a := polygonSourceDirection S d τ (σ z)
  have hJ : J z ξ * J z ξ = -1 := hJ2 z hz
  have hA := polygonTubePrincipal_physicalJet hS hτ hσ hMaps hMapsInv hInv hInvInv hs
    (J z ξ) ξ D₀
  dsimp only at hA
  rw [hEqZ] at hA
  change polygonTubePrincipal (polygonPartnerCoordinates S d e τ σ (σ z)) (J (τ (σ z)) ξ)
    (ξ, D₀ (S.first (σ z)), D₀ (S.second (σ z))) + R (τ (σ z)) ξ = 0 at hzEq
  rw [hEqZ, hA] at hzEq
  have hM : (polygonPhysicalCRFactor a (J z ξ)).IsInvertible :=
    polygonPhysicalCRFactor_isInvertible
      (polygonSourceDirection_ne_zero hS hτ hσ hMaps hInv (DiscBoundaryExpansion.openDisc_subset_surface d hs)) hJ
  apply hM.injective
  change polygonPhysicalCRFactor a (J z ξ) (D 1 + J z ξ (D Complex.I)) =
    polygonPhysicalCRFactor a (J z ξ) (-((polygonPhysicalCRFactor a (J z ξ)).inverse (R z ξ)))
  rw [polygonPhysicalCRFactor_apply a (J z ξ) hJ D, map_neg, hM.self_apply_inverse]
  exact eq_neg_of_add_eq_zero_left hzEq

end JainFirst.NativeInterface.PolygonValueTube
