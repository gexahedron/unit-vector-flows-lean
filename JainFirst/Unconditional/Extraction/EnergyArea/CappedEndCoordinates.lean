module

public import JainFirst.Floer.Polygon

/-! Inverse coordinates on the two closed sides of a strip-like end. -/

public noncomputable section

open scoped ContDiff

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer

/-- Inverse coordinates for a strip-like end, valid on both closed sides of the strip. -/
structure ClosedEndCoordinates {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}
    (e : StripLikeEnd d i) where
  toFun : ℂ → ℝ × ℝ
  smooth : ∀ w ∈ d.surface, ContDiffAt ℝ ∞ toFun w
  mem_closedStrip : ∀ w ∈ d.surface, toFun w ∈ closedStrip
  toFun_chart : ∀ q ∈ endHalfStrip (decide (i = 0)), toFun (e.toFun q) = q
  chart_toFun : ∀ w ∈ d.surface, toFun w ∈ endHalfStrip (decide (i = 0)) → e.toFun (toFun w) = w

end JainFirst.Unconditional.Extraction.EnergyArea
