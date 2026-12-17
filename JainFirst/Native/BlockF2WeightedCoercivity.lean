module

public import JainFirst.Native.BlockF2WeightGauge
public import JainFirst.Native.BlockF2NativeDerivative
import all JainFirst.Native.BlockF2NativeL4Estimate
import all JainFirst.Floer.V5.Native.Fredholm2Shift
import all JainFirst.NativeInterface.V2.Strips

/-!
# Coercivity at small two-ended weights

The exact weight conjugacy changes the differential by a bounded zeroth-order
term. The unweighted full jet estimate absorbs it for a small rate.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (F₀ F₁ : Submodule ℝ V) (J : AlmostComplexStructure V)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- The constant differential reads the last two raw weighted jet entries. -/
def nativeConstantStripDbarFourWeighted (δ : ℝ) :
    StripW1p δ planes 4 →L[ℝ] StripLp (E := V) 4 :=
  ((shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap).compLpL 4 ν).comp
    (StripW1p δ planes 4).subtypeL

@[simp]
theorem nativeConstantStripDbarFourWeighted_zero :
    nativeConstantStripDbarFourWeighted F₀ F₁ J 0 = nativeConstantStripDbarFour F₀ F₁ J := by
  unfold nativeConstantStripDbarFourWeighted nativeConstantStripDbarFour
  rfl

private theorem nativeConstantStripDbarFourWeighted_ae (δ : ℝ) (x : StripW1p δ planes 4) :
    nativeConstantStripDbarFourWeighted F₀ F₁ J δ x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + J (x.val z).2.2 := by
  have h := (shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap).coeFn_compLpL x.val
  filter_upwards [h] with z hz
  change nativeConstantStripDbarFourWeighted F₀ F₁ J δ x z = _ at hz
  rw [hz]
  simp [shiftedJetRead]

/-- Exact weight conjugacy for a constant operator on the literal completed strip. -/
theorem nativeConstantStripDbarFourWeighted_weightGauge (δ₁ δ₂ : ℝ) :
    (nativeConstantStripDbarFourWeighted F₀ F₁ J δ₂ -
          stripWeightCorrection δ₂ (δ₁ - δ₂) planes 4).comp
        (stripWeightGauge δ₁ δ₂ planes 4).toContinuousLinearMap =
      (stripWeightTargetGauge (δ₁ - δ₂) 4).toContinuousLinearMap.comp
        (nativeConstantStripDbarFourWeighted F₀ F₁ J δ₁) := by
  ext1 x
  apply Lp.ext
  let D₁ := nativeConstantStripDbarFourWeighted F₀ F₁ J δ₁
  let D₂ := nativeConstantStripDbarFourWeighted F₀ F₁ J δ₂
  let r := δ₁ - δ₂
  let y := stripWeightGauge δ₁ δ₂ planes 4 x
  let B := stripWeightCorrection δ₂ r planes 4
  change (D₂ y - B y : StripLp 4) =ᵐ[ν] stripWeightTargetGauge r 4 (D₁ x)
  filter_upwards [Lp.coeFn_sub (D₂ y) (B y), nativeConstantStripDbarFourWeighted_ae F₀ F₁ J δ₂ y,
      stripWeightCorrection_ae δ₂ r planes 4 y, stripWeightTargetGauge_ae r 4 (D₁ x),
      nativeConstantStripDbarFourWeighted_ae F₀ F₁ J δ₁ x, stripWeightGauge_ae δ₁ δ₂ planes 4 x]
    with z hsub hD₂ hB hT hD₁ hy
  change D₂ y z = _ at hD₂
  change B y z = _ at hB
  change D₁ x z = _ at hD₁
  change y.val z = _ at hy
  rw [hsub, Pi.sub_apply, hD₂, hB, hT, hD₁, hy]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]
  module

variable {F₀ F₁ J} {form : SymplecticForm V}

/-- The actual weighted native constant strip operator controls its full raw jet norm
for every sufficiently small weight. -/
theorem exists_smallWeight_norm_nativeConstantStripFour_le_mul_dbar
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε → ∃ A > (0 : ℝ), ∀ x : StripW1p δ planes 4,
      ‖x‖ ≤ A * ‖nativeConstantStripDbarFourWeighted F₀ F₁ J δ x‖ := by
  obtain ⟨C, hC, hbase⟩ := exists_norm_nativeConstantStripFour_le_mul_dbar hg h₀ h₁ htrans
  refine ⟨(2 * C)⁻¹, by positivity, fun δ hδ ↦ ?_⟩
  let D₀ := nativeConstantStripDbarFour F₀ F₁ J
  let Dδ := nativeConstantStripDbarFourWeighted F₀ F₁ J δ
  let Eδ := stripWeightCorrection 0 δ planes 4
  let B := D₀ - Eδ
  let G := stripWeightGauge δ 0 planes 4
  let T := stripWeightTargetGauge (V := V) δ 4
  have hδ' : C * |δ| ≤ 1 / 2 := by
    have h := mul_lt_mul_of_pos_left hδ hC
    have he : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC.ne']
    rw [he] at h
    exact h.le
  have hB (y : StripW1p 0 planes 4) : ‖y‖ ≤ (2 * C) * ‖B y‖ := by
    have hE : ‖Eδ y‖ ≤ |δ| * ‖y‖ := (Eδ.le_opNorm y).trans (by
      exact mul_le_mul_of_nonneg_right (norm_stripWeightCorrection_le 0 δ planes 4) (norm_nonneg _))
    have hin : D₀ y = B y + Eδ y := by simp [B]
    have htri : ‖D₀ y‖ ≤ ‖B y‖ + |δ| * ‖y‖ := by
      rw [hin]
      exact (norm_add_le _ _).trans (add_le_add_right hE _)
    have h := (hbase y).trans (mul_le_mul_of_nonneg_left htri hC.le)
    nlinarith [mul_le_mul_of_nonneg_right hδ' (norm_nonneg y)]
  have hconj : B.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ := by
    simpa only [B, D₀, Eδ, G, T, Dδ, nativeConstantStripDbarFourWeighted_zero, sub_zero] using
      nativeConstantStripDbarFourWeighted_weightGauge F₀ F₁ J δ 0
  let a := ‖G.symm.toContinuousLinearMap‖ * (2 * C) * ‖T.toContinuousLinearMap‖
  refine ⟨a + 1, by dsimp [a]; positivity, fun x ↦ ?_⟩
  have hx : B (G x) = T (Dδ x) := congrArg (fun L ↦ L x) hconj
  change ‖x‖ ≤ (a + 1) * ‖Dδ x‖
  calc ‖x‖ = ‖G.symm (G x)‖ := by rw [G.symm_apply_apply]
    _ ≤ ‖G.symm.toContinuousLinearMap‖ * ‖G x‖ := G.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖G.symm.toContinuousLinearMap‖ * ((2 * C) * ‖B (G x)‖) :=
      mul_le_mul_of_nonneg_left (hB (G x)) (norm_nonneg G.symm.toContinuousLinearMap)
    _ = ‖G.symm.toContinuousLinearMap‖ * ((2 * C) * ‖T (Dδ x)‖) := by rw [hx]
    _ ≤ a * ‖Dδ x‖ := by
      have ht := T.toContinuousLinearMap.le_opNorm (Dδ x)
      calc
        ‖G.symm.toContinuousLinearMap‖ * ((2 * C) * ‖T (Dδ x)‖)
          ≤ ‖G.symm.toContinuousLinearMap‖ * ((2 * C) * (‖T.toContinuousLinearMap‖ * ‖Dδ x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity))
              (norm_nonneg G.symm.toContinuousLinearMap)
        _ = a * ‖Dδ x‖ := by dsimp [a]; ring
    _ ≤ (a + 1) * ‖Dδ x‖ := by gcongr; linarith

/-- The small-weight constant operator has closed range in the actual strip target. -/
theorem exists_smallWeight_isClosed_range_nativeConstantStripDbarFour
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁) (htrans : Disjoint F₀ F₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      IsClosed (Set.range (nativeConstantStripDbarFourWeighted F₀ F₁ J δ)) := by
  obtain ⟨ε, hε, h⟩ := exists_smallWeight_norm_nativeConstantStripFour_le_mul_dbar hg h₀ h₁ htrans
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  let : CompleteSpace (StripW1p δ planes 4) := Submodule.topologicalClosure.completeSpace _
  let D := nativeConstantStripDbarFourWeighted F₀ F₁ J δ
  obtain ⟨A, hA, hbound⟩ := h δ hδ
  let K : ℝ≥0 := ⟨A, hA.le⟩
  have hK : (K : ℝ) = A := rfl
  have hanti : AntilipschitzWith K D := antilipschitzWith_iff_le_mul_dist.2 fun x y ↦ by
    rw [hK, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound (x - y)
  exact hanti.isClosed_range D.uniformContinuous

end JainFirst.Native.Slice.Block
