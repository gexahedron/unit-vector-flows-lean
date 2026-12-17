module

public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripSpliceSymbolBounds

/-! On either true exterior the only remaining zeroth-order difference
is the exact smooth weight transition against its directional limit. -/

public noncomputable section

open Function Set

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "value" => (ContinuousLinearMap.fst ℝ V (V × V))

/-- Compare the two actual translated exterior symbols after the fixed
component frame transport. The exterior error tends to zero at the
given weight, without any small-weight assumption on the component inverse. -/
theorem norm_exteriorSpliceWeight_commutator_le (z : Point) (B : Endo)
    (A A₀ N N₀ : Symbol) {δ : ℝ} (hδ : 0 ≤ δ) (hz : z.1 ≠ 0)
    (hFrames : ∀ j : Jet, A₀ (B j.1,B j.2.1,B j.2.2) = B (N₀ j))
    (hA : ∀ j : Jet, A j = A₀ j-stripWeightLogDerivative δ z.1 • j.1)
    (hN : ∀ j : Jet, N j = N₀ j-(if 0 ≤ z.1 then δ else -δ) • j.1) :
    ‖A.comp (stripFibreJetField (fun _ : Point ↦ B) z)-B.comp N‖ ≤
      (δ/(|z.1|^2))*‖B‖ := by
  let a := if 0 ≤ z.1 then δ else -δ
  let b := stripWeightLogDerivative δ z.1
  have hId : A.comp (stripFibreJetField (fun _ : Point ↦ B) z)-B.comp N =
      (a-b) • B.comp value := by
    apply ContinuousLinearMap.ext
    intro j
    have hV : value j = j.1 := rfl
    have hD : fderiv ℝ (fun _ : Point ↦ B) z = 0 := fderiv_const_apply B
    simp only [sub_apply,ContinuousLinearMap.comp_apply,stripFibreJetField_apply,hD,
      zero_apply,add_zero,hA,hFrames,hN,map_sub,map_smul,hV,smul_apply,sub_smul]
    change (B (N₀ j)-b • B j.1) - (B (N₀ j)-a • B j.1) =
      a • B j.1-b • B j.1
    abel
  rw [hId,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  have hR := abs_stripWeightLogDerivative_sub_directional_le hδ hz
  have hB := (ContinuousLinearMap.opNorm_comp_le B value).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  exact mul_le_mul hR hB (norm_nonneg _) (by positivity)

end JainFirst.Native.StripAnalysis
