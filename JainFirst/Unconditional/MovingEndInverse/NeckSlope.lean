module

public import JainFirst.Unconditional.MovingEndInverse.Distances
import all JainFirst.Unconditional.CompactCompositionInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Directional

/-! On the central patch compare the original smooth weight to the actual signed weight. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


local notation "value" => (ContinuousLinearMap.fst ℝ V (V × V))

theorem neck_weight {δ R η L : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (_hL : 0 ≤ L)
    (hR : 16 * (δ / η + 1) ≤ R)
    {s : ℝ} (hs : R/2 ≤ |s|) (B : Endo) (hB : ‖B‖ ≤ L)
    (X Y : Jet →L[ℝ] V)
    (h : ∀ j : Jet, X j - Y j =
      ((if 0 ≤ s then δ else -δ) - stripWeightLogDerivative δ s) • j.1) :
    ‖B.comp X - B.comp Y‖ ≤ η * L := by
  let a := (if 0 ≤ s then δ else -δ) - stripWeightLogDerivative δ s
  have ha : B.comp X - B.comp Y = a • B.comp value := by
    apply ContinuousLinearMap.ext
    intro j
    rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ← map_sub,h,map_smul]
    rfl
  have h₀ : 0 ≤ δ / η := div_nonneg hδ hη.le
  have hpos : 0 < R := by linarith
  have hne : s ≠ 0 := abs_pos.mp ((by positivity : 0 < R/2).trans_le hs)
  rw [ha,norm_smul,Real.norm_eq_abs]
  have hw : |a| ≤ η := by
    unfold a
    rw [abs_sub_comm]
    exact (abs_stripWeightLogDerivative_sub_directional_le hδ hne).trans
      (far_weight_le hδ hη hR (by linarith))
  have hb := (ContinuousLinearMap.opNorm_comp_le B value).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  exact mul_le_mul hw (hb.trans hB) (norm_nonneg _) hη.le

end JainFirst.Native.StripAnalysis
