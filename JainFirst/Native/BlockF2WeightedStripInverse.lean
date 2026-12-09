module

public import JainFirst.Native.BlockF2WeightedCoercivity
public import JainFirst.Native.BlockF2ConstantStripInverse
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.NativeInterface.V2.Strips

/-!
# Invertibility of the native constant strip at small weights

The weight gauges give an exact conjugacy to a bounded perturbation of the
invertible unweighted operator.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F₀ F₁ : Submodule ℝ V} {J : AlmostComplexStructure V} {form : SymplecticForm V}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

/-- Every sufficiently small two-ended weight gives an invertible constant
differential on the actual native `W¹,⁴` domain and `L⁴` target. -/
theorem exists_smallWeight_nativeConstantStripDbarFourWeighted_isInvertible
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (nativeConstantStripDbarFourWeighted F₀ F₁ J δ).IsInvertible := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_nativeConstantStripFour_le_mul_dbar hg h₀ h₁ htrans
  refine ⟨C⁻¹, inv_pos.2 hC, fun δ hδ ↦ ?_⟩
  let : CompleteSpace (StripW1p 0 planes 4) := Submodule.topologicalClosure.completeSpace _
  let D := nativeConstantStripDbarFour F₀ F₁ J
  let Dδ := nativeConstantStripDbarFourWeighted F₀ F₁ J δ
  let R := stripWeightCorrection 0 δ planes 4
  let M := D - R
  have hD : Function.Surjective D := nativeConstantStripDbarFour_surjective hg h₀ h₁ htrans
  have hδ' : C * |δ| < 1 := by
    simpa [hC.ne'] using mul_lt_mul_of_pos_left hδ hC
  have hsmall : C * ‖M - D‖ < 1 := by
    have hnorm : ‖M - D‖ = ‖R‖ := by
      have hcancel : M - D = -R := by
        change D - R - D = -R
        abel
      rw [hcancel]
      exact ContinuousLinearMap.opNorm_neg R
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left (norm_stripWeightCorrection_le 0 δ planes 4) hC.le).trans_lt hδ'
  obtain ⟨A, hA⟩ := ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt hD hbound hsmall
  let G := stripWeightGauge δ 0 planes 4
  let T := stripWeightTargetGauge (V := V) δ 4
  have hG : M.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ := by
    simpa only [M, D, R, G, T, Dδ, nativeConstantStripDbarFourWeighted_zero, sub_zero] using
      nativeConstantStripDbarFourWeighted_weightGauge F₀ F₁ J δ 0
  refine ⟨G.trans (A.trans T.symm), ?_⟩
  ext1 x
  change T.symm (A (G x)) = Dδ x
  have hAx : A (G x) = M (G x) := congrArg (fun f ↦ f (G x)) hA
  have hGx : M (G x) = T (Dδ x) := congrArg (fun f ↦ f x) hG
  rw [hAx, hGx, T.symm_apply_apply]

end JainFirst.Native.Slice.Block
