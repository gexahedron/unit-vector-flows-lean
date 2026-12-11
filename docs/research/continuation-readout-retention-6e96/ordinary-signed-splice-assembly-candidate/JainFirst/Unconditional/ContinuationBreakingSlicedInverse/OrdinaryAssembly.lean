module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.GaugeTransport
public import JainFirst.Native.StripAnalysis.StripFibreCutOperator
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Floer.StripDomain

/-!
# Algebra and numerical choices for the original ordinary signed splice

Research source: no compiler acceptance is asserted. The completed equality
below does not identify independent coefficient representatives. Both partitions
are derived from the actual complementary fibre identities. The final numerical
lemma chooses one tolerance before any neck; it does not put a Tendsto premise
on an arbitrary previously selected family of cutoff maps.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section CompletedOperators

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((V × V × V) →L[ℝ] V) ∞ ν

/-- Two coefficients of the same actual weighted operator give the same
completed smooth-weight operator. Only the genuine source gauge is cancelled. -/
theorem completed_smoothWeight_operator_eq
    (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (δ : ℝ) (A B : Symbol)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0, v, 0) = v)
    (hB : ∀ᵐ z ∂ν, ∀ v : V, B z (0, v, 0) = v)
    (hD : stripJetOperator δ P p A = stripJetOperator δ P p B) :
    stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ) =
      stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol B δ) := by
  let G := stripWeightGauge δ 0 P p
  let T := stripWeightTargetGauge (V := V) δ p
  have hGA := stripJetOperator_smoothWeightSplice_gauge P p A δ hA
  have hGB := stripJetOperator_smoothWeightSplice_gauge P p B δ hB
  have hComp :
      (stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ)).comp
          G.toContinuousLinearMap =
        (stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol B δ)).comp
          G.toContinuousLinearMap :=
    hGA.trans ((congrArg (fun D ↦ T.toContinuousLinearMap.comp D) hD).trans hGB.symm)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := G.surjective x
  exact DFunLike.congr_fun hComp y

end CompletedOperators

section Partitions

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The ordinary translated patch and the untranslated central patch form
both completed partitions. The two reverse maps are the actual returned maps;
neither partition is supplied as a completed-operator hypothesis. -/
theorem native_signed_twoPatch_partitions
    (PO PK PW : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (shift : ℝ) (χ : ℝ × ℝ → ℝ)
    (AO : StripFibreMap (shiftedStripPlanes PO shift) PW)
    (DO : StripFibreMap PW (shiftedStripPlanes PO shift))
    (AK : StripFibreMap PK PW) (DK : StripFibreMap PW PK)
    (hO : ∀ z ∈ Floer.closedStrip, ∀ v : V,
      AO.toFun z (DO.toFun z v) = χ z • v)
    (hK : ∀ z ∈ Floer.closedStrip, ∀ v : V,
      AK.toFun z (DK.toFun z v) = (1 - χ z) • v) :
    (AK.sourceMap 0 p).comp (DK.sourceMap 0 p) +
        (nativeFibrePatch p shift AO).comp (nativeFibreSourceCut p shift DO) =
      ContinuousLinearMap.id ℝ (StripW1p 0 PW p) ∧
    (AK.targetMap p).comp (DK.targetMap p) +
        (nativeFibreMerge p shift AO).comp (nativeFibreCut p shift DO) =
      ContinuousLinearMap.id ℝ (StripLp (E := V) p) := by
  let planes : Bool → Bool → ℝ → Submodule ℝ V :=
    fun b ↦ if b then PK else shiftedStripPlanes PO shift
  let cut : ∀ b, StripFibreMap PW (planes b)
    | false => DO
    | true => DK
  let put : ∀ b, StripFibreMap (planes b) PW
    | false => AO
    | true => AK
  have hp : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ v : V,
      ∑ b, (put b).toFun z ((cut b).toFun z v) = v := by
    filter_upwards [Floer.openStrip_ae] with z hz v
    have hzClosed : z ∈ Floer.closedStrip := ⟨hz.1.le, hz.2.le⟩
    simp only [Fintype.sum_bool]
    change AK.toFun z (DK.toFun z v) + AO.toFun z (DO.toFun z v) = v
    rw [hK z hzClosed v, hO z hzClosed v, ← add_smul, sub_add_cancel, one_smul]
  have hs := stripFibrePartition_source cut put p 0 le_rfl hp
  have ht := stripFibrePartition_target cut put p hp
  simp only [Fintype.sum_bool] at hs ht
  change (AK.sourceMap 0 p).comp (DK.sourceMap 0 p) +
    (AO.sourceMap 0 p).comp (DO.sourceMap 0 p) = _ at hs
  change (AK.targetMap p).comp (DK.targetMap p) +
    (AO.targetMap p).comp (DO.targetMap p) = _ at ht
  constructor
  · simpa only [nativeFibrePatch_comp_sourceCut] using hs
  · simpa only [nativeFibreMerge_comp_cut] using ht

end Partitions

private theorem eventually_ratio_le (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ C / R ≤ ε := by
  filter_upwards [eventually_ge_atTop (max 1 (C / ε))] with R hR
  have hRone : 1 ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hCR : C / ε ≤ R := (le_max_right _ _).trans hR
  refine ⟨hRone, (div_le_iff₀ hRpos).2 ?_⟩
  have h := (div_le_iff₀ hε).1 hCR
  nlinarith only [h]

/-- Fix the accuracy from the finite splice and physical-column budgets,
then choose the neck. The ordinary error is the actual tolerance plus its
smooth-weight and cutoff terms; the central error is its cutoff term. -/
theorem exists_accuracy_eventually_signedSplice_budgets
    (δ d BO BK CF CR CC CP I : ℝ)
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hBO : 0 ≤ BO) (hBK : 0 ≤ BK)
    (hCF : 0 ≤ CF) (hCR : 0 ≤ CR) (hCC : 0 ≤ CC) (hCP : 0 ≤ CP) :
    ∃ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      64 ≤ R ∧
      let eo := ε + δ / (R / 4) ^ 2 * BO + (64 * d / R) * BO
      let ek := (64 * d / R) * BK
      0 ≤ eo ∧ 0 ≤ ek ∧
      CF * (eo + ek) ≤ 1 / 2 ∧
      CR * (eo + ek) < 1 ∧
      CC * eo ≤ 1 ∧
      (δ / R) * I + CP * eo ≤ 1 / 2 := by
  let Z := 1 + CF + CR + CC + CP
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hCFZ : CF ≤ Z := by dsimp [Z]; linarith
  have hCRZ : CR ≤ Z := by dsimp [Z]; linarith
  have hCCZ : CC ≤ Z := by dsimp [Z]; linarith
  have hCPZ : CP ≤ Z := by dsimp [Z]; linarith
  let η := 1 / (8 * Z)
  have hη : 0 < η := by dsimp [η]; positivity
  have hZη : Z * η = 1 / 8 := by
    dsimp [η]
    field_simp [ne_of_gt hZ]
  let ε := η / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let C := 16 * δ * BO + 64 * d * (BO + BK)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (64 : ℝ),
    eventually_ratio_le C (η / 2) (by positivity),
    eventually_ratio_le (δ * I) (1 / 8) (by norm_num)] with R hR64 hDecay hPhase
  have hRone : 1 ≤ R := hDecay.1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hRR : R ≤ R ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hRone hRpos.le]
  have hQuad : δ / (R / 4) ^ 2 ≤ 16 * δ / R := by
    apply (div_le_div_iff₀ (sq_pos_of_pos (div_pos hRpos (by norm_num))) hRpos).2
    have h := mul_le_mul_of_nonneg_left hRR hδ
    nlinarith only [h]
  let eo := ε + δ / (R / 4) ^ 2 * BO + (64 * d / R) * BO
  let ek := (64 * d / R) * BK
  have heo : 0 ≤ eo := by dsimp [eo]; positivity
  have hek : 0 ≤ ek := by dsimp [ek]; positivity
  have hSum : eo + ek ≤ η := by
    calc
      eo + ek ≤ ε + (16 * δ / R) * BO + (64 * d / R) * BO +
          (64 * d / R) * BK := by
        dsimp [eo, ek]
        exact add_le_add_right
          (add_le_add_right
            (add_le_add_left (mul_le_mul_of_nonneg_right hQuad hBO) ε)
            ((64 * d / R) * BO)) ((64 * d / R) * BK)
      _ = ε + C / R := by dsimp [C]; ring
      _ ≤ ε + η / 2 := add_le_add_left hDecay.2 ε
      _ = η := by dsimp [ε]; ring
  have hBudget (c : ℝ) (hc : 0 ≤ c) (hcZ : c ≤ Z) :
      c * (eo + ek) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hSum hc).trans
      ((mul_le_mul_of_nonneg_right hcZ hη.le).trans_eq hZη)
  have hColumn : CC * eo ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hek) hCC).trans
      (hBudget CC hCC hCCZ)
  have hResponse : CP * eo ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hek) hCP).trans
      (hBudget CP hCP hCPZ)
  have hPhase' : (δ / R) * I ≤ 1 / 8 := by
    calc
      (δ / R) * I = (δ * I) / R := by ring
      _ ≤ 1 / 8 := hPhase.2
  refine ⟨hR64, heo, hek, ?_, ?_, ?_, ?_⟩
  · exact (hBudget CF hCF hCFZ).trans (by norm_num)
  · exact (hBudget CR hCR hCRZ).trans_lt (by norm_num)
  · exact hColumn.trans (by norm_num)
  · linarith only [hPhase', hResponse]

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
