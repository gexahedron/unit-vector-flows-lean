module

public import JainFirst.NativeInterface.PolygonAffineParameterSection

/-! Adding a fixed Hamiltonian parameter changes the centred state derivative
by the actual smooth zeroth-order coefficient on its compact source window. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1800000

variable {P Z V Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The true fibre derivative of the Banach Hamiltonian coefficient at a fixed
parameter, before restoring the scalar compact window. -/
def polygonAffineFibreCoefficient (C : P × (Z × V) → Y →L[ℝ] (ℝ →L[ℝ] V))
    (r : Y) (q : P × (Z × V)) : V →L[ℝ] V :=
  let i := (ContinuousLinearMap.inr ℝ P (Z × V)).comp (ContinuousLinearMap.inr ℝ Z V)
  let e := (ContinuousLinearMap.apply ℝ V 1).comp (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] V) r)
  e.comp ((fderiv ℝ C q).comp i)

theorem polygonAffineFibreCoefficient_apply (C : P × (Z × V) → Y →L[ℝ] (ℝ →L[ℝ] V))
    (r : Y) (q : P × (Z × V)) (v : V) (t : ℝ) :
    fderiv ℝ C q (0, (0,v)) r t = t • polygonAffineFibreCoefficient C r q v := by
  let L := fderiv ℝ C q (0, (0,v)) r
  change L t = t • L 1
  rw [← map_smul, smul_eq_mul, mul_one]

theorem contDiffOn_polygonAffineFibreCoefficient
    {C : P × (Z × V) → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × (Z × V))}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U) (r : Y) :
    ContDiffOn ℝ ∞ (polygonAffineFibreCoefficient C r) U := by
  exact contDiffOn_const.clm_comp ((hC.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_comp contDiffOn_const)

variable {n : ℕ} (S : SobolevData) (d : Domain n) [ProperSpace P] [ProperSpace Z] [ProperSpace V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)

local notation "W" => PolygonW1p S d F p
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "ν" => polygonSurfaceMeasure S d

/-- In the literal completed derivative a true vertical variation contributes
only the value multiplied by the original weight and the compact cutoff. -/
theorem fderiv_polygonParameterOperator_center_map_ae
    (background : BoundedContinuousFunction αₛ (Z × V))
    (read : W →L[ℝ] BoundedContinuousFunction αₛ (Z × V))
    (window : Lp ℝ p ν) (χ : ℂ → ℝ)
    (hχ : (window : αₛ → ℝ) =ᵐ[ν] fun w ↦ S.weight w.val * χ w.val)
    {C : P × (Z × V) → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × (Z × V))}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U) (a : P)
    (hb : (0,a) ∈ polygonSpatialRegion S d p F background read U)
    (v : W) (r : Y) (ξ : ℂ → V) (hRead : ∀ w : αₛ, read v w = (0,ξ w.val)) :
    polygonSurfaceLpEquiv S d p
      (fderiv ℝ (polygonParameterOperator S d p F background read window C U hC.continuousOn)
        ((0,a) : W × P) ((v,0) : W × P) r)
        =ᵐ[ν] fun w ↦ S.weight w.val • (χ w.val • polygonAffineFibreCoefficient C r (a,background w) (ξ w.val)) := by
  have h := fderiv_polygonParameterOperator_surface_ae S d p F background read window hU hC
    (0,a) hb (v,0) r
  filter_upwards [h,hχ] with w hw hwin
  rw [hw]
  change fderiv ℝ C (a, background w + read 0 w) (0, read v w) r (window w) = _
  rw [map_zero, zero_apply, add_zero, hRead w, polygonAffineFibreCoefficient_apply, hwin, smul_smul]

end JainFirst.NativeInterface
