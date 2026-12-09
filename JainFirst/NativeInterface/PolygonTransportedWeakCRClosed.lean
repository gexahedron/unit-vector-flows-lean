module

public import JainFirst.NativeInterface.PolygonTransportedWeakCR
public import JainFirst.NativeInterface.PolygonClosedWindowWeakJet

/-! The moving polygon's genuine weak Cauchy–Riemann equation retains local
(Lᵖ) control all the way to the nonpunctured labelled sides. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] {n : ℕ} {d e : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- The exact physical weak equation extends with local derivative bounds to
the punctured closed surface when its actual source inverse is smooth there. -/
theorem transportedValue_isWeakCauchyRiemannOn_surface (hS : S.Valid d) {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hσAt : ∀ z ∈ e.surface, ContDiffAt ℝ ∞ σ z)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface) (hInvInv : LeftInvOn τ σ e.surface)
    (v : PolygonW1p S d F p) (J : ℂ → V → V →L[ℝ] V) (R : ℂ → V → V)
    (hJ2 : ∀ z ∈ Floer.openDisc, J z (T.valueAt v (σ z)) * J z (T.valueAt v (σ z)) = -1)
    (hEq : ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc,
      let ξ := T.valueAt v w
      let D := (polygonEuclideanJetCoefficient S w (v.val w)).2
      polygonTubePrincipal (polygonPartnerCoordinates S d e τ σ w) (J (τ w) ξ)
        (ξ, D (S.first w), D (S.second w)) + R (τ w) ξ = 0) :
    IsWeakCauchyRiemannOn p e.surface J
      (fun z ξ ↦ -((polygonPhysicalCRFactor (polygonSourceDirection S d τ (σ z)) (J z ξ)).inverse (R z ξ)))
      (T.valueAt v ∘ σ) := by
  let U : Set ℂ := {z | ContDiffAt ℝ 1 σ z}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun _ (hz : ContDiffAt ℝ 1 σ _) ↦ hz.eventually (by simp)
  have hE : e.surface ⊆ U := fun z hz ↦ (hσAt z hz).of_le
    (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hΦ : ContDiffOn ℝ 1 σ U := fun z hz ↦ (show ContDiffAt ℝ 1 σ z from hz).contDiffWithinAt
  have hD (z : ℂ) (hz : z ∈ e.surface) : (fderiv ℝ σ z).det ≠ 0 := by
    have hi := fderivWithin_polygonTransport_isInvertible hσ hτ hMapsInv hMaps hInvInv hInv hz
    have hd := (hσAt z hz).differentiableAt (by simp)
    rw [hd.fderivWithin (e.uniqueDiffOn_surface z hz)] at hi
    obtain ⟨E, hE'⟩ := hi
    rw [← hE']
    exact E.toLinearEquiv.isUnit_det'.ne_zero
  have hInterior := interior_polygonSurface e
  have hiMap : MapsTo σ (interior e.surface) Floer.openDisc := hInterior ▸
    mapsTo_polygonTransport_openDisc hσ hτ hMapsInv hMaps hInvInv hInv
  obtain ⟨hc, hm, hDeriv, hmD⟩ := T.comp_closedWindow_weakJet hS v hU hE hΦ hInvInv.injOn hD hMapsInv hiMap
  refine isWeakCauchyRiemannOn_iff.mpr ⟨hc, hm, _, hDeriv, hmD, ?_⟩
  let Ω : Opens ℂ := ⟨Floer.openDisc, isOpen_ball⟩
  have hWeak := T.transportedValue_isWeakCauchyRiemannOn_openDisc hS hτ hσ hMaps hMapsInv hInv hInvInv
    v J R hJ2 hEq
  change IsWeakCauchyRiemannOn p (Ω : Set ℂ) J _ _ at hWeak
  obtain ⟨_, _, D, hD₀, _, hEq₀⟩ := isWeakCauchyRiemannOn_iff_of_isOpen.1 hWeak
  have hOpen : Opens.interior e.surface = Ω := Opens.ext_iff.2 hInterior
  rw [hOpen] at hDeriv
  have hDerivEq := hDeriv.ae_eq hD₀
  rw [hInterior]
  filter_upwards [hDerivEq,hEq₀] with w hD hE
  rwa [hD]

end JainFirst.NativeInterface.PolygonValueTube
