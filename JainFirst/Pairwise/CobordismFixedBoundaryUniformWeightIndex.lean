module

public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
public import TauCeti.Analysis.Fredholm.ContinuousFamily
import all JainFirst.Native.BlockF2WeightGauge

/-!
# Index throughout an already verified weight interval

Changing the exponential rate on the original raw jets gives an exact
bounded conjugacy to an affine path on the zero-weight domain. Once the
literal operators are Fredholm at every weight in the interval, index
constancy needs no new local smallness threshold.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise

open NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripWeightCorrection stripWeightCorrection_ae stripWeightGauge
  stripWeightTargetGauge stripWeightLogDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundary_weightCorrection_smul (P : Planes) (a : ℝ) :
    stripWeightCorrection 0 a P 4 = a • stripWeightCorrection 0 1 P 4 := by
  ext1 x
  apply Lp.ext
  rw [smul_apply]
  filter_upwards [stripWeightCorrection_ae 0 a P 4 x, stripWeightCorrection_ae 0 1 P 4 x,
    Lp.coeFn_smul a (stripWeightCorrection 0 1 P 4 x)] with z hz h₁ hs
  rw [hz, hs, Pi.smul_apply, h₁]
  simp only [stripWeightLogDerivative, one_mul, smul_smul]

variable [CompleteSpace V]

/-- On any common positive Fredholm interval already verified for the
same exact centre symbol, every weight has the same index as weight
zero. This does not shrink the interval using a per-strip norm bound. -/
theorem cobordismFixedBoundary_stripJetOperator_index_eq_zeroWeight_of_interval
    (P : Planes) (A : Lp (Jet →L[ℝ] V) ∞ ν)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0, v, 0) = v)
    {η : ℝ}
    (hFred : ∀ a : ℝ, 0 ≤ a → a < η → (stripJetOperator a P 4 A).IsFredholm) :
    ∀ δ : ℝ, 0 ≤ δ → δ < η →
      (stripJetOperator δ P 4 A).index = (stripJetOperator 0 P 4 A).index := by
  let D (a : ℝ) := stripJetOperator a P 4 A
  let E (a : ℝ) := D 0 - a • stripWeightCorrection 0 1 P 4
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hGauge (a : ℝ) :
      (E a).comp (stripWeightGauge a 0 P 4).toContinuousLinearMap =
        (stripWeightTargetGauge (V := V) a 4).toContinuousLinearMap.comp (D a) := by
    have H := stripJetOperator_weightGauge a 0 P 4 A hA
    rw [sub_zero, fixedBoundary_weightCorrection_smul] at H
    exact H
  have hEF (a : ℝ) (ha : a ∈ Ico (0 : ℝ) η) : (E a).IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_of_comp_eq (stripWeightGauge a 0 P 4)
      (stripWeightTargetGauge (V := V) a 4) (hGauge a).symm).mp (hFred a ha.1 ha.2)
  intro δ hδ hsmall
  have hWeight : (D δ).index = (E δ).index := by
    calc
      (D δ).index = ((stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap.comp (D δ)).index :=
        ((D δ).index_equiv_comp (stripWeightTargetGauge (V := V) δ 4)).symm
      _ = ((E δ).comp (stripWeightGauge δ 0 P 4).toContinuousLinearMap).index :=
        congrArg ContinuousLinearMap.index (hGauge δ).symm
      _ = (E δ).index := (E δ).index_comp_equiv (stripWeightGauge δ 0 P 4)
  have hHom : (E δ).index = (D 0).index := by
    apply ContinuousLinearMap.index_eq_of_segment (E δ) (D 0)
    intro t
    let a : ℝ := (1 - (t : ℝ)) * δ
    have ha₀ : 0 ≤ a := mul_nonneg (sub_nonneg.mpr t.property.2) hδ
    have haδ : a ≤ δ := by
      simpa only [a, one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) hδ
    have he : (1 - (t : ℝ)) • E δ + (t : ℝ) • D 0 = E a := by
      dsimp only [E, a]
      ext1 x
      simp only [add_apply, sub_apply, smul_apply]
      rw [smul_sub, smul_smul, sub_add_eq_add_sub, ← add_smul, sub_add_cancel, one_smul]
    rw [he]
    exact hEF a ⟨ha₀, haδ.trans_lt hsmall⟩
  exact hWeight.trans hHom

end JainFirst.Pairwise
