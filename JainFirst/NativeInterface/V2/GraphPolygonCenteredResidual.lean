module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
public import JainFirst.NativeInterface.V2.PolygonResidualGerm
public import JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
import all JainFirst.NativeInterface.PolygonCylindricalResidual
import all JainFirst.NativeInterface.Sobolev

/-! Read the true normalized polygon center in its original source
coordinates. The zero displacement uses the actual zero raw jet. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

theorem polygonSourceDirection_eq_first_of_eqOn_id {n : ℕ} {d : Domain n} (S : SobolevData)
    {τ : ℂ → ℂ} (hτ : EqOn τ id d.surface) {w : ℂ} (hw : w ∈ d.surface) :
    polygonSourceDirection S d τ w = S.first w := by
  rw [polygonSourceDirection, fderivWithin_congr' hτ hw, fderivWithin_id (d.uniqueDiffOn_surface w hw)]
  rfl

theorem polygonW1p_zero_rawJet {n : ℕ} {d : Domain n} (S : SobolevData)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V) :
    (((0 : PolygonW1p S d F p).val) : ℂ → V × V × V) =ᵐ[S.measure]
      weightedJet S d (fun _ ↦ (0 : V)) := by
  filter_upwards [Lp.coeFn_zero (V × V × V) p S.measure] with w hw
  rw [show ((0 : PolygonW1p S d F p).val : ℂ → V × V × V) w = 0 from hw]
  simp only [weightedJet,fderivWithin_const_apply,zero_apply,Prod.mk_zero_zero,smul_zero]

variable {V E : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "N" => graphPolygonTransportedTubeMap G φ labels hn d₀ A (a) (fun _ ↦ (0 : Fibre))

theorem graphPolygonTransportedTubeMap_center_zero_eqOn :
    EqOn (N) u d₀.val.surface := by
  intro w hw
  have hτ := harmonicNormalizedSource_center_id hn d₀ hw
  have h := graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ A
    (harmonicNormalizedSource_center_mem hn d₀) (fun _ ↦ (0 : Fibre)) hw
  rw [show (Mₐ).discTransport (a) w = w from hτ] at h
  exact h.trans (A.tube_zero G φ labels hw)

theorem graphPolygon_cylindricalResidual_center_zero
    (Q : PolygonData ((Mₐ).domain (a)) form) {w : ℂ} (hw : w ∈ openDisc) :
    (cylindricalPolygonResidual (Sₐ) d₀.val Q ((Mₐ).discTransport (a)) (N) w : Fibre) =
      Q.residualAlong u w ((Sₐ).first w) := by
  let τ := (Mₐ).discTransport (a)
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have hw₀ : τ w = w := harmonicNormalizedSource_center_id hn d₀ hwS
  have he : (N) =ᶠ[𝓝 (τ w)] u := by
    rw [hw₀]
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact graphPolygonTransportedTubeMap_center_zero_eqOn G φ labels hn d₀ A
      (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hz)
  rw [cylindricalPolygonResidual_eq_of_eventuallyEq (Sₐ) Q τ he]
  change Q.residualAlong u (τ w) (polygonSourceDirection (Sₐ) d₀.val τ w) = _
  rw [polygonSourceDirection_eq_first_of_eqOn_id (Sₐ) (harmonicNormalizedSource_center_id hn d₀) hwS,hw₀]

end JainFirst.NativeInterface.V2
