module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout

/-! Exact end profiles and common round/symplectic readout of one actual physical frame. -/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

/-- All data refer to one and the same original physical frame. The
positive rate is the already selected actual closed-strip rate. -/
structure MixedStageCobordismRelativeNativeRoundProfile {u : C(Square, (Xₘ D))}
    (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u) where
  rate : ℝ
  e : (Rₘ D) ≃L[ℝ] (Fₘ D)
  rate_pos : 0 < rate
  readout : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u) (u (side b,mid)) (!b) rate
  matrix : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-rate * |s|))
  round : mixedStageCobordismRelativeRoundReadout D F e
  area : ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y) =
    (nativeForm D).eval₂ (u (mid,mid)) x y

end JainFirst.Pairwise
