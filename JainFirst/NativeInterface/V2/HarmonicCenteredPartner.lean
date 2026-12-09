module

public import JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
public import JainFirst.NativeInterface.PolygonInteriorLinearization
import all JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev

/-! The original harmonic Sobolev frame is complex-linear. At the marked
centre its partner coordinates are literally the second raw jet direction. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "A" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "τ" => MovingAffineEnds.discTransport (A) (a)
local notation "σ" => MovingAffineEnds.discTransportInverse (A) (a)

theorem harmonicPolygonSobolevData_second (w : ℂ) :
    (S).second w = Complex.I * (S).first w := by
  unfold harmonicPolygonSobolevData AffineEndRadii.polygonSobolevData
  rfl

theorem harmonicPolygonPartnerCoordinates_center {w : ℂ} (hw : w ∈ d₀.val.surface) :
    polygonPartnerCoordinates (S) d₀.val d₀.val (τ) (σ) w = (0,1) := by
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  have hτ : EqOn (τ) id d₀.val.surface := harmonicNormalizedSource_center_id hn d₀
  have hσ : EqOn (σ) id d₀.val.surface := by
    intro z hz
    have h := (harmonicNormalizedSource_transport_realized hn d₀
      (harmonicNormalizedSource_center_mem hn d₀)).2.1 hz
    rw [show (τ) z = z from hτ hz] at h
    exact h
  apply (SobolevData.sourceFrame_isInvertible hS hw).injective
  rw [sourceFrame_polygonPartnerCoordinates_center hS hτ hσ hw,
    SobolevData.sourceFrame_apply, ← harmonicPolygonSobolevData_second hn d₀ δ]
  simp

theorem harmonicPolygonTubePrincipal_center_apply
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℂ} (hw : w ∈ d₀.val.surface) (J : V →L[ℝ] V) (q : V × V × V) :
    polygonTubePrincipal (polygonPartnerCoordinates (S) d₀.val d₀.val (τ) (σ) w) J q =
      q.2.2 - J q.2.1 := by
  rw [harmonicPolygonPartnerCoordinates_center hn d₀ δ hw,polygonTubePrincipal_apply]
  simp only [zero_smul,zero_sub,one_smul]
  exact neg_add_eq_sub _ _

end JainFirst.NativeInterface.V2
