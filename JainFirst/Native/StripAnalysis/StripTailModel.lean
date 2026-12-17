module

public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Function.Lp.Norm
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.NativeInterface.V2.Strips

/-! A full-strip model agrees with the actual framed symbol on a deep tail.
A smooth longitudinal cutoff makes its operator a small perturbation of the
constant chord operator on the original growing weighted completion. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2 JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The positive depth on an input or output collar, without changing its strip coordinates. -/
@[expose] def signedStripTailLength (out : Bool) (q : Point) : ℝ :=
  if out then -q.1 else q.1

theorem contDiff_signedStripTailLength (out : Bool) :
    ContDiff ℝ ∞ (signedStripTailLength out) := by
  cases out
  · exact contDiff_fst
  · exact contDiff_fst.neg

/-- The longitudinal cutoff reaches one at the next unit of signed depth. -/
@[expose] def stripTailModelCutoff (out : Bool) (R : ℝ) (q : Point) : ℝ :=
  Real.smoothTransition (signedStripTailLength out q - R)

theorem contDiff_stripTailModelCutoff (out : Bool) (R : ℝ) :
    ContDiff ℝ ∞ (stripTailModelCutoff out R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_signedStripTailLength out).sub contDiff_const)

/-- The pointwise symbol of the existing constant chord operator. -/
def stripTailConstantSymbol (J : Endomorphism) : Symbol := stripPrincipalJet J

theorem stripTailConstantSymbol_apply (J : Endomorphism) (v : Jet) :
    stripTailConstantSymbol J v = v.2.1 + J v.2.2 := by
  unfold stripTailConstantSymbol stripPrincipalJet
  rfl

/-- Principal and zeroth coefficient convergence control the full raw symbol. -/
theorem norm_stripTailSymbol_sub_constant_le (A : Symbol) (J J₀ S : Endomorphism)
    (hA : ∀ v : Jet, A v = v.2.1 + J v.2.2 + S v.1) :
    ‖A - stripTailConstantSymbol J₀‖ ≤ ‖J - J₀‖ + ‖S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : (A - stripTailConstantSymbol J₀) v = (J - J₀) v.2.2 + S v.1 := by
    rw [sub_apply,hA,stripTailConstantSymbol_apply,sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖(J - J₀) v.2.2‖ + ‖S v.1‖ := norm_add_le _ _
    _ ≤ ‖J - J₀‖ * ‖v‖ + ‖S‖ * ‖v‖ := by
      exact add_le_add
        (((J - J₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_snd_le v.2).trans (norm_snd_le v)) (norm_nonneg _)))
        ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)))
    _ = (‖J - J₀‖ + ‖S‖) * ‖v‖ := (add_mul _ _ _).symm

/-- The actual framed symbol on the remote collar extends to the full strip. -/
@[expose] def literalStripTailSymbol (out : Bool) (R : ℝ) (J : Endomorphism)
    (M : Point → Symbol) (q : Point) : Symbol :=
  stripTailConstantSymbol J + stripTailModelCutoff out R q • (M q - stripTailConstantSymbol J)

theorem literalStripTailSymbol_eq_constant (out : Bool) (R : ℝ) (J : Endomorphism)
    (M : Point → Symbol) {q : Point} (hq : signedStripTailLength out q ≤ R) :
    literalStripTailSymbol out R J M q = stripTailConstantSymbol J := by
  rw [literalStripTailSymbol,stripTailModelCutoff,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq),zero_smul,add_zero]

theorem literalStripTailSymbol_eq_actual (out : Bool) (R : ℝ) (J : Endomorphism)
    (M : Point → Symbol) {q : Point} (hq : R + 1 ≤ signedStripTailLength out q) :
    literalStripTailSymbol out R J M q = M q := by
  rw [literalStripTailSymbol,stripTailModelCutoff,
    Real.smoothTransition.one_of_one_le (by linarith),one_smul]
  abel

private theorem constantStripJetSymbol_eventuallyEq (J : Endomorphism) :
    (constantStripJetSymbol J : Point → Symbol) =ᵐ[ν] fun _ ↦ stripTailConstantSymbol J := by
  filter_upwards [constantStripJetSymbol_ae J] with q hq
  exact ContinuousLinearMap.ext fun v ↦ (hq v).trans (stripTailConstantSymbol_apply J v).symm

variable [CompleteSpace V]

/-- The model acts on the original growing strip at the prescribed weight.
The constant model has the stipulated fixed trace planes and inverse. -/
theorem exists_invertible_literal_stripTailModel
    (out : Bool) (start δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (planes : Bool → Submodule ℝ V) (J : Endomorphism) (M : Point → Symbol)
    (hM : ContinuousOn M {q | q ∈ openStrip ∧ start < signedStripTailLength out q})
    (hClose : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q → ‖M q - stripTailConstantSymbol J‖ ≤ ε)
    (hInv : (stripConstantPrincipal J δ (fun b _ ↦ planes b) p).IsInvertible) :
    ∃ R ≥ start + 1, ∃ model : Lp Symbol ∞ ν,
      (model : Point → Symbol) =ᵐ[ν] literalStripTailSymbol out R J M ∧
      (stripJetOperator δ (fun b _ ↦ planes b) p model).IsInvertible := by
  let Q : Bool → ℝ → Submodule ℝ V := fun b _ ↦ planes b
  let D₀ := stripConstantPrincipal J δ Q p
  let C : ℝ := ‖D₀.inverse‖ + 1
  let ε : ℝ := (2*C)⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : 0 < ε := inv_pos.mpr (mul_pos (by norm_num) hC)
  obtain ⟨L,hL⟩ := hClose ε hε
  let R := max (start + 1) L
  have hR : start + 1 ≤ R := le_max_left _ _
  let χ := stripTailModelCutoff out R
  let A₀ : Symbol := stripTailConstantSymbol J
  let Δ (q : Point) : Symbol := χ q • (M q - A₀)
  have hLen := (contDiff_signedStripTailLength out).continuous
  have hχ := (contDiff_stripTailModelCutoff out R).continuous
  have hStrip : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOpen : IsOpen {q | q ∈ openStrip ∧ start < signedStripTailLength out q} :=
    hStrip.inter (isOpen_lt continuous_const hLen)
  have hΔ : ContinuousOn Δ openStrip := by
    intro q hq
    by_cases hDeep : start < signedStripTailLength out q
    · have hAt := hM.continuousAt (hOpen.mem_nhds ⟨hq,hDeep⟩)
      exact (hχ.continuousAt.smul (hAt.sub continuousAt_const)).continuousWithinAt
    · have hqR : signedStripTailLength out q < R := by linarith [le_of_not_gt hDeep]
      have hZero : Δ =ᶠ[𝓝 q] (fun _ ↦ (0 : Symbol)) := by
        filter_upwards [(isOpen_lt hLen continuous_const).mem_nhds hqR] with w hw
        have hwR : signedStripTailLength out w < R := hw
        simp [Δ,χ,stripTailModelCutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hwR.le)]
      exact (continuousAt_congr hZero).2 continuousAt_const |>.continuousWithinAt
  have hBound : ∀ᵐ q ∂ν, ‖Δ q‖ ≤ ε := by
    filter_upwards [ae_restrict_mem hStrip.measurableSet] with q hq
    by_cases hqR : signedStripTailLength out q ≤ R
    · simpa [Δ,χ,stripTailModelCutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hqR)] using hε.le
    · have hLR : L < signedStripTailLength out q :=
        (le_max_right (start + 1) L).trans_lt (lt_of_not_ge hqR)
      change ‖stripTailModelCutoff out R q • (M q - stripTailConstantSymbol J)‖ ≤ ε
      rw [stripTailModelCutoff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hL q hq hLR)
  let hMem := memLp_top_of_bound (hΔ.aestronglyMeasurable hStrip.measurableSet) ε hBound
  let dLp := hMem.toLp Δ
  have hdLp : ‖dLp‖ ≤ ε := by
    apply Lp.norm_top_le_of_ae_bound hε.le
    filter_upwards [hMem.coeFn_toLp,hBound] with q hq hb
    rwa [hq]
  let model := constantStripJetSymbol J + dLp
  have hModel : (model : Point → Symbol) =ᵐ[ν] literalStripTailSymbol out R J M := by
    filter_upwards [Lp.coeFn_add (constantStripJetSymbol J) dLp,
      constantStripJetSymbol_eventuallyEq J,hMem.coeFn_toLp] with q hSum hA hD
    rw [hSum,Pi.add_apply,hA,hD]
    rfl
  have hSum : stripJetOperator δ Q p model = D₀ + stripJetOperator δ Q p dLp := by
    change _ = stripConstantPrincipal J δ (fun b _ ↦ planes b) p + _
    rw [← stripJetOperator_constantStripJetSymbol p δ planes J]
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    simp only [add_apply]
    filter_upwards [stripJetOperator_ae δ Q p model v,
      stripJetOperator_ae δ Q p (constantStripJetSymbol J) v,stripJetOperator_ae δ Q p dLp v,
      Lp.coeFn_add (stripJetOperator δ Q p (constantStripJetSymbol J) v) (stripJetOperator δ Q p dLp v),
      Lp.coeFn_add (constantStripJetSymbol J) dLp] with q hm hc hd hAdd hMAdd
    rw [hm,hAdd,Pi.add_apply,hc,hd,hMAdd,Pi.add_apply,add_apply]
  have hNorm : ‖stripJetOperator δ Q p model - D₀‖ ≤ ε := by
    have hCancel : D₀ + stripJetOperator δ Q p dLp - D₀ = stripJetOperator δ Q p dLp := by abel
    rw [hSum,hCancel]
    exact (norm_stripJetOperator_le δ Q p dLp).trans hdLp
  have hSmall : C * ‖stripJetOperator δ Q p model - D₀‖ < 1 := calc
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hNorm hC.le
    _ = 1 / 2 := by
      change C * (2*C)⁻¹ = 1/2
      rw [← div_eq_mul_inv]
      apply (div_eq_iff (mul_ne_zero (by norm_num) hC.ne')).2
      ring
    _ < 1 := by norm_num
  let : CompleteSpace (StripW1p δ Q p) := Submodule.topologicalClosure.completeSpace _
  have hInv₀ : D₀.IsInvertible := hInv
  exact ⟨R,hR,model,hModel,hInv₀.of_mul_norm_sub_lt (by dsimp [C]; linarith) hSmall⟩

end JainFirst.Native.StripAnalysis
