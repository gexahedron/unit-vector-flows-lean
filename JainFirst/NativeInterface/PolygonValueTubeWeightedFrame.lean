module

public import JainFirst.NativeInterface.PolygonValueTube
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Multiply the genuine polygon inverse frame by its positive cylindrical
weight while keeping a linear equivalence in each tangent fibre. -/

public noncomputable section

open Manifold
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- The weighted inverse frame attached to the same completed polygon map. -/
@[expose] def weightedFrame (v : PolygonW1p S d F p) (u : ℂ → M) (w : ℂ) :
    TangentSpace I (u w) ≃L[ℝ] E :=
  let e := (tangentSpaceCastModel I (u w)).trans (tangentSpaceCastModel I (T.map v w)).symm
  (e.trans (T.frame v w)).trans
    (if h : S.weight w = 0 then ContinuousLinearEquiv.refl ℝ E
      else (LinearEquiv.smulOfNeZero ℝ E (S.weight w) h).toContinuousLinearEquiv)

theorem weightedFrame_apply (hS : S.Valid d) (v : PolygonW1p S d F p)
    (u : ℂ → M) {w : ℂ} (hw : w ∈ d.surface) (a : TangentSpace I (u w)) :
    T.weightedFrame v u w a = S.weight w • T.frame v w
      ((tangentSpaceCastModel I (T.map v w)).symm (tangentSpaceCastModel I (u w) a)) := by
  have h := (hS.2.2.2.2.2 w hw).1.ne'
  simp only [weightedFrame, h, dite_false, ContinuousLinearEquiv.trans_apply]
  rfl

end JainFirst.NativeInterface.PolygonValueTube
