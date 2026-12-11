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

section WeightedAssembly

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Y" => StripLp (E := V) 4

/-- Assemble the genuine weighted one-phase inverse from two actual fibre
patches. This lemma derives both partitions and the two different gauge
factors, then invokes the production component-cut splice theorem. The
geometric caller below supplies every displayed commutator and phase bound. -/
theorem exists_weighted_onePhaseInverse_of_actual_twoPatch
    (PO PK PW : Bool → ℝ → Submodule ℝ V) (δ shift : ℝ)
    (L : Lp ((V × V × V) →L[ℝ] V) ∞ ν)
    (hLong : ∀ᵐ z ∂ν, ∀ v : V, L z (0, v, 0) = v)
    (DO : StripW1p 0 PO 4 →L[ℝ] Y) (DK : StripW1p 0 PK 4 →L[ℝ] Y)
    (QO : Y →L[ℝ] StripW1p 0 PO 4) (QK : Y →L[ℝ] StripW1p 0 PK 4)
    (hQO : DO.comp QO = ContinuousLinearMap.id ℝ Y)
    (hQK : DK.comp QK = ContinuousLinearMap.id ℝ Y)
    (hFiniteO : FiniteDimensional ℝ DO.ker) (hFiniteK : FiniteDimensional ℝ DK.ker)
    (hRankO : Module.finrank ℝ DO.ker ≤ 1) (hRankK : Module.finrank ℝ DK.ker = 0)
    (AO : StripFibreMap (shiftedStripPlanes PO shift) PW)
    (CO : StripFibreMap PW (shiftedStripPlanes PO shift))
    (AK : StripFibreMap PK PW) (CK : StripFibreMap PW PK)
    (χ : Point → ℝ)
    (hPartitionO : ∀ z ∈ Floer.closedStrip, ∀ v : V,
      AO.toFun z (CO.toFun z v) = χ z • v)
    (hPartitionK : ∀ z ∈ Floer.closedStrip, ∀ v : V,
      AK.toFun z (CK.toFun z v) = (1 - χ z) • v)
    (B H eo ek : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (heo : 0 ≤ eo) (hek : 0 ≤ ek)
    (hPutO : ‖nativeFibrePatch 4 shift AO‖ ≤ B)
    (hCutO : ‖nativeFibreCut 4 shift CO‖ ≤ B)
    (hPutK : ‖AK.sourceMap 0 4‖ ≤ B) (hCutK : ‖CK.targetMap 4‖ ≤ B)
    (hNormQO : ‖QO‖ ≤ H) (hNormQK : ‖QK‖ ≤ H)
    (hForwardO :
      ‖(stripJetOperator 0 PW 4 (stripSmoothWeightSpliceSymbol L δ)).comp
          (nativeFibrePatch 4 shift AO) - (nativeFibreMerge 4 shift AO).comp DO‖ ≤ eo)
    (hReverseO :
      ‖DO.comp (nativeFibreSourceCut 4 shift CO) - (nativeFibreCut 4 shift CO).comp
          (stripJetOperator 0 PW 4 (stripSmoothWeightSpliceSymbol L δ))‖ ≤ eo)
    (hForwardK :
      ‖(stripJetOperator 0 PW 4 (stripSmoothWeightSpliceSymbol L δ)).comp
          (AK.sourceMap 0 4) - (AK.targetMap 4).comp DK‖ ≤ ek)
    (hReverseK :
      ‖DK.comp (CK.sourceMap 0 4) - (CK.targetMap 4).comp
          (stripJetOperator 0 PW 4 (stripSmoothWeightSpliceSymbol L δ))‖ ≤ ek)
    (hForwardSmall : H * B * (Real.exp |δ|) ^ 2 * (eo + ek) ≤ 1 / 2)
    (hReverseSmall : H * B * (Real.exp |δ| * (1 + |δ|)) ^ 2 * (eo + ek) < 1)
    (phase : StripW1p δ PW 4 →L[ℝ] ℝ)
    (column : ℝ →L[ℝ] StripW1p δ PW 4) (c Bphase Ccolumn : ℝ)
    (hc : c ≠ 0) (hBphase : 0 ≤ Bphase)
    (hPhase : ‖c • phase‖ ≤ Bphase) (hColumn : ‖column‖ ≤ Ccolumn)
    (hColumnDefect : ‖(stripJetOperator δ PW 4 L).comp column‖ ≤ 1)
    (hPhaseSmall :
      let A := 2 * (Real.exp |δ| * (1 + |δ|)) * Real.exp |δ| * B ^ 2 * H
      ‖(c • phase).comp column - ContinuousLinearMap.id ℝ ℝ‖ +
        Bphase * ((2 * A) * ‖(stripJetOperator δ PW 4 L).comp column‖) ≤ 1 / 2) :
    let A := 2 * (Real.exp |δ| * (1 + |δ|)) * Real.exp |δ| * B ^ 2 * H
    ∃ Q : Y →L[ℝ] StripW1p δ PW 4,
      (stripJetOperator δ PW 4 L).comp Q = ContinuousLinearMap.id ℝ Y ∧
      Q.range = phase.ker ∧
      InjOn (stripJetOperator δ PW 4 L) (phase.ker : Set (StripW1p δ PW 4)) ∧
      ((stripJetOperator δ PW 4 L).prod phase).IsInvertible ∧
      Module.finrank ℝ (stripJetOperator δ PW 4 L).ker = 1 ∧
      ‖Q‖ ≤ (1 + 2 * (Ccolumn + 2 * A) * Bphase) * (2 * A) := by
  classical
  let g := Real.exp |δ| * (1 + |δ|)
  let t := Real.exp |δ|
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have ht : 0 ≤ t := (Real.exp_pos _).le
  let A := 2 * g * t * B ^ 2 * H
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let localSource : Bool → Type := fun b ↦ if b then StripW1p 0 PK 4 else StripW1p 0 PO 4
  letI : ∀ b, NormedAddCommGroup (localSource b) := fun b ↦ by cases b <;> infer_instance
  letI : ∀ b, NormedSpace ℝ (localSource b) := fun b ↦ by cases b <;> infer_instance
  let localD : ∀ b, localSource b →L[ℝ] Y
    | false => DO
    | true => DK
  let localInverse : ∀ b, Y →L[ℝ] localSource b
    | false => QO
    | true => QK
  let cut₀ : ∀ b, StripW1p 0 PW 4 →L[ℝ] localSource b
    | false => nativeFibreSourceCut 4 shift CO
    | true => CK.sourceMap 0 4
  let put₀ : ∀ b, localSource b →L[ℝ] StripW1p 0 PW 4
    | false => nativeFibrePatch 4 shift AO
    | true => AK.sourceMap 0 4
  let targetCut₀ : Bool → Y →L[ℝ] Y
    | false => nativeFibreCut 4 shift CO
    | true => CK.targetMap 4
  let targetPut₀ : Bool → Y →L[ℝ] Y
    | false => nativeFibreMerge 4 shift AO
    | true => AK.targetMap 4
  obtain ⟨hSource₀, hTarget₀⟩ :=
    native_signed_twoPatch_partitions PO PK PW 4 shift χ AO CO AK CK hPartitionO hPartitionK
  have hSourceSum : (∑ b, (put₀ b).comp (cut₀ b)) =
      ContinuousLinearMap.id ℝ (StripW1p 0 PW 4) := by
    simpa only [Fintype.sum_bool] using hSource₀
  have hTargetSum : (∑ b, (targetPut₀ b).comp (targetCut₀ b)) =
      ContinuousLinearMap.id ℝ Y := by
    simpa only [Fintype.sum_bool] using hTarget₀
  let G := stripWeightGauge δ 0 PW 4
  let T := stripWeightTargetGauge (V := V) δ 4
  let D := stripJetOperator δ PW 4 L
  let D₀ := stripJetOperator 0 PW 4 (stripSmoothWeightSpliceSymbol L δ)
  let cut := fun b ↦ (cut₀ b).comp G.toContinuousLinearMap
  let put := fun b ↦ G.symm.toContinuousLinearMap.comp (put₀ b)
  let targetCut := fun b ↦ (targetCut₀ b).comp T.toContinuousLinearMap
  let targetPut := fun b ↦ T.symm.toContinuousLinearMap.comp (targetPut₀ b)
  obtain ⟨hSource, hTarget, hDefect⟩ :=
    native_component_cuts_smoothWeightGauge_transport PW 4 L δ hLong
      localD cut₀ put₀ targetCut₀ targetPut₀ hSourceSum hTargetSum
  obtain ⟨_hG, hGinv, hT, _hTinv⟩ := native_component_cut_gauge_norms PW 4 δ
  let error : Bool → ℝ := fun b ↦ if b then ek else eo
  have hError (b : Bool) : 0 ≤ error b := by
    cases b
    · exact heo
    · exact hek
  have hPut₀ (b : Bool) : ‖put₀ b‖ ≤ B := by
    cases b
    · exact hPutO
    · exact hPutK
  have hCut₀ (b : Bool) : ‖targetCut₀ b‖ ≤ B := by
    cases b
    · exact hCutO
    · exact hCutK
  have hInverse (b : Bool) : (localD b).comp (localInverse b) =
      ContinuousLinearMap.id ℝ Y := by
    cases b
    · exact hQO
    · exact hQK
  have hInverseNorm (b : Bool) : ‖localInverse b‖ ≤ H := by
    cases b
    · exact hNormQO
    · exact hNormQK
  have hForward₀ (b : Bool) :
      ‖D₀.comp (put₀ b) - (targetPut₀ b).comp (localD b)‖ ≤ error b := by
    cases b
    · exact hForwardO
    · exact hForwardK
  have hReverse₀ (b : Bool) :
      ‖(localD b).comp (cut₀ b) - (targetCut₀ b).comp D₀‖ ≤ error b := by
    cases b
    · exact hReverseO
    · exact hReverseK
  have hPut (b : Bool) : ‖put b‖ ≤ g * B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hGinv (hPut₀ b) (norm_nonneg _) hg)
  have hTargetCut (b : Bool) : ‖targetCut b‖ ≤ B * t :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hCut₀ b) hT (norm_nonneg _) hB)
  have hForward (b : Bool) :
      ‖D.comp (put b) - (targetPut b).comp (localD b)‖ ≤ t * error b :=
    (hDefect b).2.2.1.trans (mul_le_mul_of_nonneg_left (hForward₀ b) ht)
  have hReverse (b : Bool) :
      ‖(localD b).comp (cut b) - (targetCut b).comp D‖ ≤ error b * g :=
    (hDefect b).2.2.2.trans (mul_le_mul_of_nonneg_right (hReverse₀ b) hg)
  have hQT (b : Bool) :
      ‖localInverse b‖ * ‖targetCut b‖ ≤ H * (B * t) :=
    mul_le_mul (hInverseNorm b) (hTargetCut b) (norm_nonneg _) hH
  have hPQ (b : Bool) :
      ‖put b‖ * ‖localInverse b‖ ≤ (g * B) * H :=
    mul_le_mul (hPut b) (hInverseNorm b) (norm_nonneg _) (mul_nonneg hg hB)
  have hForwardBudget :
      (∑ b, (t * error b) * (‖localInverse b‖ * ‖targetCut b‖)) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ b, (t * error b) * (H * (B * t)) := by
        exact Finset.sum_le_sum (fun b _ ↦
          mul_le_mul_of_nonneg_left (hQT b) (mul_nonneg ht (hError b)))
      _ = H * B * t ^ 2 * (eo + ek) := by
        simp only [Fintype.sum_bool]
        change (t * ek) * (H * (B * t)) + (t * eo) * (H * (B * t)) = _
        ring
      _ ≤ 1 / 2 := hForwardSmall
  have hReverseBudget :
      (∑ b, ‖put b‖ * (‖localInverse b‖ * (error b * g))) < 1 := by
    calc
      _ ≤ ∑ b, ((g * B) * H) * (error b * g) := by
        apply Finset.sum_le_sum
        intro b _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hPQ b) (mul_nonneg (hError b) hg)
      _ = H * B * g ^ 2 * (eo + ek) := by
        simp only [Fintype.sum_bool]
        change ((g * B) * H) * (ek * g) + ((g * B) * H) * (eo * g) = _
        ring
      _ < 1 := hReverseSmall
  have hSpliceBound :
      (∑ b, ‖put b‖ * (‖localInverse b‖ * ‖targetCut b‖)) ≤ A := by
    calc
      _ ≤ ∑ _b : Bool, ((g * B) * H) * (B * t) := by
        apply Finset.sum_le_sum
        intro b _
        rw [← mul_assoc]
        exact mul_le_mul (hPQ b) (hTargetCut b) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hg hB) hH)
      _ = A := by simp only [Fintype.sum_bool]; dsimp [A]; ring
  have hFinite (b : Bool) : FiniteDimensional ℝ (localD b).ker := by
    cases b
    · exact hFiniteO
    · exact hFiniteK
  have hOther (b : Bool) (hb : b ≠ false) : Module.finrank ℝ (localD b).ker = 0 := by
    cases b
    · exact (hb rfl).elim
    · exact hRankK
  exact exists_onePhaseInverse_of_component_cuts D localD cut put targetCut targetPut
    localInverse hInverse hSource hTarget (fun b ↦ t * error b) (fun b ↦ error b * g)
    hForward hReverse hForwardBudget hReverseBudget hFinite false hRankO hOther
    phase column c A Bphase Ccolumn hc hA hBphase hSpliceBound
    hPhase hColumn hColumnDefect hPhaseSmall

end WeightedAssembly

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
