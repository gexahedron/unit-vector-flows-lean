module

public import JainFirst.NativeInterface.PolygonAffineParameterSection
import all JainFirst.NativeInterface.PolygonAffineParameterSection

/-! The true joint derivative at an arbitrary Hamiltonian parameter and
arbitrary completed polygon state. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1600000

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

theorem polygonAffineParameterSection_surface_ae
    {C : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × Z)}
    (hC : ContinuousOn C U) (base : X → Target)
    (r : Y) (b : X) (hb : b ∈ polygonSpatialRegion S d p F background read U) :
    polygonSurfaceLpEquiv S d p
      (polygonAffineParameterSection S d p F background read window hC base (r,b)) =ᵐ[ν] fun w ↦
      polygonSurfaceLpEquiv S d p (base b) w +
        C (b.2, background w + read b.1 w) r (window w) := by
  let K := polygonParameterOperator S d p F background read window C U hC b r
  change polygonSurfaceLpEquiv S d p (base b + K) =ᵐ[ν] _
  rw [map_add]
  filter_upwards [Lp.coeFn_add (polygonSurfaceLpEquiv S d p (base b)) (polygonSurfaceLpEquiv S d p K),
    polygonParameterOperator_surface_ae S d p F background read window C U hC b hb r] with w hsum hcoef
  rw [hsum,Pi.add_apply]
  exact congrArg ((polygonSurfaceLpEquiv S d p (base b) w) + ·) hcoef

theorem hasFDerivAt_polygonAffineParameterSection_joint
    {C : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × Z)}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U) (base : X → Target)
    (r : Y) (b : X) (hb : b ∈ polygonSpatialRegion S d p F background read U)
    {D : X →L[ℝ] Target} (hD : HasFDerivAt base D b) :
    let K := polygonParameterOperator S d p F background read window C U hC.continuousOn
    HasFDerivAt (polygonAffineParameterSection S d p F background read window hC.continuousOn base)
      ((D + (fderiv ℝ K b).flip r).comp (ContinuousLinearMap.snd ℝ Y X) +
        (K b).comp (ContinuousLinearMap.fst ℝ Y X)) ((r,b) : Y × X) := by
  let K := polygonParameterOperator S d p F background read window C U hC.continuousOn
  have hKb : DifferentiableAt ℝ K b :=
    ((contDiffOn_polygonParameterOperator S d p F background read window hU hC b hb).contDiffAt
      ((isOpen_polygonSpatialRegion S d p F background read hU).mem_nhds hb)).differentiableAt (by simp)
  let π₁ := ContinuousLinearMap.fst ℝ Y X
  let π₂ := ContinuousLinearMap.snd ℝ Y X
  have hs := hD.comp ((r,b) : Y × X) π₂.hasFDerivAt
  have hk := (hKb.hasFDerivAt.comp ((r,b) : Y × X) π₂.hasFDerivAt).clm_apply π₁.hasFDerivAt
  have hj := hs.add hk
  have hMap : (D.comp π₂) +
        (((K ∘ ⇑π₂) ((r,b) : Y × X)).comp π₁ + ((fderiv ℝ K b).comp π₂).flip (π₁ (r,b))) =
      (D + (fderiv ℝ K b).flip r).comp π₂ + (K b).comp π₁ := by
    apply ContinuousLinearMap.ext
    intro v
    change D v.2 + (K b v.1 + (fderiv ℝ K b v.2) r) =
      (D v.2 + (fderiv ℝ K b v.2) r) + K b v.1
    abel
  rw [hMap] at hj
  exact hj

end JainFirst.NativeInterface
