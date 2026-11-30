module

public import JainFirst.NativeInterface.PolygonAffineInteriorTest

/-! The pure map derivative of the completed affine section, on the original
weighted jet space and without restricting the direction to test functions. -/

public noncomputable section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1600000

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n+1) → ℂ → Submodule ℝ V)
  (background : d.surface →ᵇ (Z × V))
  (read : PolygonW1p S d F p →L[ℝ] (d.surface →ᵇ (Z × V)))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => PolygonW1p S d F p
local notation "X" => (W × P)
local notation "Jet" => (V × V × V)
local notation "ν" => polygonSurfaceMeasure S d

theorem fderiv_polygonAffineParameterSection_center_map_ae
    {A : P × (Z × V) → Jet →L[ℝ] V} {C : P × (Z × V) → ℝ →L[ℝ] V}
    {H : P × (Z × V) → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × (Z × V))}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hC : ContDiffOn ℝ ∞ C U) (hH : ContDiffOn ℝ ∞ H U)
    (a : P) (param : Y) (hCenter : (0,a) ∈ polygonSpatialRegion S d p F background read U)
    (hWindow : ∀ (v : W) (w : d.surface), fderiv ℝ C (a,background w) (0,read v w) = 0)
    (χ : ℂ → ℝ) (hχ : (window : d.surface → ℝ) =ᵐ[ν] fun w ↦ S.weight w.val * χ w.val)
    (v : W) (ξ : ℂ → V) (hRead : ∀ w : d.surface, read v w = (0,ξ w.val)) :
    polygonSurfaceLpEquiv S d p
      (fderiv ℝ (fun b ↦ polygonAffineParameterSection S d p F background read window hH.continuousOn
        (polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn)
        (param,b)) ((0,a) : X) ((v,0) : X)) =ᵐ[ν] fun w ↦
      A (a,background w) (v.val w.val) +
        S.weight w.val • (χ w.val • polygonAffineFibreCoefficient H param (a,background w) (ξ w.val)) := by
  let F₀ := polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn
  let K := polygonParameterOperator S d p F background read window H U hH.continuousOn
  let c : X := (0,a)
  let D₀ := fderiv ℝ F₀ c ((v,0) : X)
  let DK := fderiv ℝ K c ((v,0) : X) param
  have hOpen := (isOpen_polygonSpatialRegion S d p F background read hU).mem_nhds hCenter
  have hD₀ : DifferentiableAt ℝ F₀ c :=
    (((contDiffOn_polygonSpatialSection S d p F background read window hU hA hC) c hCenter).contDiffAt
      hOpen).differentiableAt (by simp)
  have h := hasFDerivAt_polygonAffineParameterSection_state S d p F background read window
    hU hH F₀ param c hCenter hD₀.hasFDerivAt
  have hSum := DFunLike.congr_fun h.fderiv ((v,0) : X)
  change _ = D₀ + DK at hSum
  rw [hSum,map_add]
  filter_upwards [Lp.coeFn_add (polygonSurfaceLpEquiv S d p D₀) (polygonSurfaceLpEquiv S d p DK),
    fderiv_polygonSpatialSection_center_map_ae S d p F background read window hU hA hC a hCenter hWindow v,
    fderiv_polygonParameterOperator_center_map_ae S d p F background read window χ hχ hU hH a hCenter
      v param ξ hRead] with w hadd h₀ hK
  rw [hadd,Pi.add_apply,h₀,hK]

end JainFirst.NativeInterface
