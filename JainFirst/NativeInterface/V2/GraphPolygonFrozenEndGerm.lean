module

public import JainFirst.NativeInterface.V2.GraphPolygonCenteredResidual
import all JainFirst.NativeInterface.PolygonCylindricalResidual

/-! At the normalized center, freezing any tube displacement commutes with
reading the literal cylindrical source direction. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option maxHeartbeats 650000

variable {V E : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "A" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "Tube" => F.tube G φ labels

/-- Freezing the displacement before taking the source jet at the center
gives the physical cylindrical residual of the corresponding tube map. -/
theorem graphPolygon_cylindricalResidual_center_constant
    (Q : PolygonData ((A).domain (a)) form) {w : ℂ} (hw : w ∈ openDisc) (x : Fibre) :
    let N := graphPolygonTransportedTubeMap G φ labels hn d₀ F (a) (fun _ ↦ x)
    (cylindricalPolygonResidual (S) d₀.val Q ((A).discTransport (a)) N w : Fibre) =
      Q.residualAlong (fun z ↦ (Tube) (z,x)) w ((S).first w) := by
  dsimp only
  let τ := (A).discTransport (a)
  let N := graphPolygonTransportedTubeMap G φ labels hn d₀ F (a) (fun _ ↦ x)
  let f := fun z ↦ (Tube) (z,x)
  have hws := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have hτw : τ w = w := harmonicNormalizedSource_center_id hn d₀ hws
  have hτ : EqOn τ id d₀.val.surface := harmonicNormalizedSource_center_id hn d₀
  have hN : N =ᶠ[𝓝 (τ w)] f := by
    rw [hτw]
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have hzS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hz
    have hzτ : τ z = z := hτ hzS
    have h := graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ F
      (harmonicNormalizedSource_center_mem hn d₀) (fun _ ↦ x) hzS
    change N (τ z) = f z at h
    rwa [hzτ] at h
  rw [cylindricalPolygonResidual_eq_of_eventuallyEq (S) Q τ hN]
  change Q.residualAlong f (τ w) (polygonSourceDirection (S) d₀.val τ w) = _
  rw [polygonSourceDirection_eq_first_of_eqOn_id (S) hτ hws,hτw]

end JainFirst.NativeInterface.V2
