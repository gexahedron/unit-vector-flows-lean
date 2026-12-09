module

public import JainFirst.NativeInterface.PolygonAffineJointDerivative

/-! Read the joint affine equation in the original ambient complex-plane
measure from the exact physical residual on the source subtype. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1200000

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V P Z Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : BoundedContinuousFunction ↥d.surface Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] BoundedContinuousFunction ↥d.surface Z)
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => (Subtype (fun w : Lp (V × V × V) p S.measure ↦ w ∈ PolygonW1p S d F p))
local notation "X" => (W × P)
local notation "Target" => (PolygonLp (V := V) S p)
local notation "ν" => polygonSurfaceMeasure S d

theorem polygonAffineParameterSection_ae_of_surface
    {C : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × Z)}
    (hC : ContinuousOn C U) (base : X → Target)
    (r : Y) (b : X) (hb : b ∈ polygonSpatialRegion S d p F background read U)
    (R : ℂ → V)
    (hR : ∀ᵐ w : d.surface ∂ν, polygonSurfaceLpEquiv S d p (base b) w +
        C (b.2, background w + read b.1 w) r (window w) = R w.val) :
    polygonAffineParameterSection S d p F background read window hC base (r,b) =ᵐ[S.measure] R := by
  let f := polygonAffineParameterSection S d p F background read window hC base (r,b)
  have hf := (polygonAffineParameterSection_surface_ae S d p F background read window hC base r b hb).trans hR
  simpa only [LinearIsometryEquiv.symm_apply_apply, f] using polygonSurfaceLpEquiv_symm_ae S d p _ hf

end JainFirst.NativeInterface
