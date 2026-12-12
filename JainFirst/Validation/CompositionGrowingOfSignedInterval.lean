module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
public import JainFirst.GluingSpliceWeights
public import JainFirst.StripGluingInverse
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-!
# Continuation of isomorphisms through a strip-weight chart

The actual normalized chord may have time-dependent complex structure
and nonzero zeroth-order term. We retain its gauge and original gap.
No uniform inverse bound on the parameter interval is assumed.
At each limit weight a lower estimate at that weight alone suffices.
-/
@[expose] public noncomputable section
open Function Set
namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem isInvertible_weightChart_iff (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (G : X ≃L[ℝ] Z) (T : Y ≃L[ℝ] Y)
    (h : B.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp A) :
    A.IsInvertible ↔ B.IsInvertible := by
  have he (x : X) : B (G x) = T (A x) := DFunLike.congr_fun h x
  constructor
  · rintro ⟨e,he'⟩
    refine ⟨G.symm.trans (e.trans T), ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    change T (e (G.symm z)) = B z
    have hq : e (G.symm z) = A (G.symm z) := DFunLike.congr_fun he' _
    rw [hq, ← he, G.apply_symm_apply]
  · rintro ⟨e,he'⟩
    refine ⟨G.trans (e.trans T.symm), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change T.symm (e (G x)) = A x
    have hq : e (G x) = B (G x) := DFunLike.congr_fun he' _
    rw [hq, he, T.symm_apply_apply]

/-- A norm limit of isomorphisms with a lower bound on the *limit*
is an isomorphism. Only one nearby inverse is used. -/
theorem isInvertible_of_closure_and_lower [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℝ] Y)
    (hc : A ∈ closure {T : X →L[ℝ] Y | T.IsInvertible})
    {C : ℝ} (hC : 0 < C) (h : ∀ x, ‖x‖ ≤ C * ‖A x‖) :
    A.IsInvertible := by
  obtain ⟨B,hB,hd⟩ := Metric.mem_closure_iff.mp hc (1 / (4*C)) (by positivity)
  rw [dist_eq_norm] at hd
  obtain ⟨e,he⟩ := (show B.IsInvertible from hB)
  let S := e.symm.toContinuousLinearMap
  have hS (y : Y) : B (S y) = y := by
    rw [← he]
    exact e.apply_symm_apply y
  have herr : ‖A.comp S - ContinuousLinearMap.id ℝ Y‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 1/2)
    intro y
    change ‖A (S y) - y‖ ≤ 1/2 * ‖y‖
    have ha : ‖A (S y) - y‖ ≤ (1/4) * ‖A (S y)‖ := by
      calc
        _ = ‖(A-B) (S y)‖ := by
          change ‖A (S y) - y‖ = ‖A (S y) - B (S y)‖
          rw [hS]
        _ ≤ ‖A-B‖ * ‖S y‖ := (A-B).le_opNorm _
        _ ≤ 1/(4*C) * (C * ‖A (S y)‖) :=
          mul_le_mul hd.le (h (S y)) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    have hb : ‖A (S y)‖ ≤ ‖A (S y) - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (A (S y) - y) y
    linarith only [ha,hb,norm_nonneg y]
  obtain ⟨Q,hQ,_⟩ := StripGluing.exists_rightInverse_of_approx_half A S herr
  have hinj : Injective A := by
    intro x y hxy
    have heq := h (x-y)
    rw [map_sub,hxy,sub_self,norm_zero,mul_zero] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm heq (norm_nonneg _)))
  have honto : Surjective A := fun y ↦ ⟨Q y, DFunLike.congr_fun hQ y⟩
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr honto),rfl⟩

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.isInvertible_weightChart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isInvertible_weightChart_iff

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.isInvertible_of_closure_and_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isInvertible_of_closure_and_lower

end JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology ContDiff
namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm
open Floer NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν

open StripGluing (jetWeightShear jetWeightShear_apply norm_jetWeightShear_le jetWeightShear_neg_apply)

variable (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)]

private theorem shear_lower (a : ℝ) (w : Jet) :
    ‖w‖ ≤ (1+|a|) * ‖(w.1,w.2.1 + a • w.1,w.2.2)‖ := by
  calc
    ‖w‖ = ‖jetWeightShear (-a) (jetWeightShear a w)‖ := by rw [jetWeightShear_neg_apply]
    _ ≤ ‖jetWeightShear (V := E) (-a)‖ * ‖jetWeightShear a w‖ :=
      (jetWeightShear (-a)).le_opNorm _
    _ ≤ (1+|-a|) * ‖jetWeightShear a w‖ :=
      mul_le_mul_of_nonneg_right (norm_jetWeightShear_le _) (norm_nonneg _)
    _ = _ := by rw [abs_neg,jetWeightShear_apply]

/-- One signed ratio is exactly one on each half-strip. Reversing
the shear controls all three old jet slots, not just the value slot.
There is no loss at the origin and no change of the trace planes. -/
theorem growing_norm_le_two_directional (σ : ℝ)
    (hPosDir : |σ| ≤ σ-0) (hNegDir : |-σ| ≤ σ-0) (x : StripW1p σ P p) :
    ‖x‖ ≤ (1+|σ|) * (‖stripDirectionalSource σ 0 σ hPosDir P p x‖ +
      ‖stripDirectionalSource σ 0 (-σ) hNegDir P p x‖) := by
  let u := (stripDirectionalSource σ 0 σ hPosDir P p x).val
  let v := (stripDirectionalSource σ 0 (-σ) hNegDir P p x).val
  let f : Lp ℝ p ν := (Lp.memLp u).norm.toLp _
  let g : Lp ℝ p ν := (Lp.memLp v).norm.toLp _
  have hf : ‖f‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp] with z hz
    change f z = ‖u z‖ at hz
    rw [hz,Real.norm_of_nonneg (norm_nonneg _)]
  have hg : ‖g‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp v).norm.coeFn_toLp] with z hz
    change g z = ‖v z‖ at hz
    rw [hz,Real.norm_of_nonneg (norm_nonneg _)]
  change ‖x.val‖ ≤ (1+|σ|) * (‖u‖ + ‖v‖)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((norm_add_le f g).trans (add_le_add hf hg)) (show 0 ≤ 1+|σ| by positivity))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_add f g, (Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp,
    stripDirectionalSource_ae σ 0 σ hPosDir P p x,
    stripDirectionalSource_ae σ 0 (-σ) hNegDir P p x] with z hfg hf' hg' hu hv
  change f z = ‖u z‖ at hf'
  change g z = ‖v z‖ at hg'
  change u z = _ at hu
  change v z = _ at hv
  rw [hfg,Pi.add_apply,hf',hg',Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rcases le_total 0 z.1 with hz | hz
  · have hr : stripDirectionalRatio σ 0 σ z = 1 := by
      rw [stripDirectionalRatio,abs_of_nonneg hz,show σ*z.1 + (0-σ)*z.1 = 0 by ring,Real.exp_zero]
    rw [hr,one_smul] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg (v z)))
      (show 0 ≤ 1+|σ| by positivity))
    rw [hu]
    exact shear_lower σ _
  · have hr : stripDirectionalRatio σ 0 (-σ) z = 1 := by
      rw [stripDirectionalRatio,abs_of_nonpos hz,
        show -σ*z.1 + (0-σ)*(-z.1) = 0 by ring,Real.exp_zero]
    rw [hr,one_smul] at hv
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (u z)))
      (show 0 ≤ 1+|σ| by positivity))
    rw [hv]
    simpa only [abs_neg] using shear_lower (-σ) (x.val z)

private theorem one_directional_estimate (M : Symbol)
    (hM : ∀ᵐ z ∂ν, ∀ v : E, M z (0,v,0) = v)
    (σ a : ℝ) (ha : |a| ≤ σ-0)
    (h : (stripJetOperator 0 P p (stripDirectionalSymbol M a)).IsInvertible) :
    ∃ C ≥ (0:ℝ), ∀ x : StripW1p σ P p,
      ‖stripDirectionalSource σ 0 a ha P p x‖ ≤ C * ‖stripJetOperator σ P p M x‖ := by
  let S := stripDirectionalSource σ 0 a ha P p
  let T := stripDirectionalTarget (E := E) σ 0 a ha p
  obtain ⟨e,he⟩ := h
  refine ⟨‖e.symm.toContinuousLinearMap‖ * ‖T‖,by positivity,?_⟩
  intro x
  let y := stripJetOperator σ P p M x
  have hx : e (S x) = T y :=
    (DFunLike.congr_fun he (S x)).trans
      (DFunLike.congr_fun (stripJetOperator_directional σ 0 a ha P p M hM) x)
  change ‖S x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T‖ * ‖y‖
  calc
    _ = ‖e.symm (T y)‖ := by rw [← hx,e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T y‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖T‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- The growing norm is coercive whenever both same-rate directional
models are isomorphisms. No translation invariance is required here. -/
theorem growing_lower_of_two_directional (M : Symbol)
    (hM : ∀ᵐ z ∂ν, ∀ v : E, M z (0,v,0) = v)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hPosDir : (stripJetOperator 0 P p (stripDirectionalSymbol M σ)).IsInvertible)
    (hNegDir : (stripJetOperator 0 P p (stripDirectionalSymbol M (-σ))).IsInvertible) :
    ∃ C > (0:ℝ), ∀ x : StripW1p σ P p, ‖x‖ ≤ C * ‖stripJetOperator σ P p M x‖ := by
  have hp : |σ| ≤ σ-0 := by rw [abs_of_nonneg hσ,sub_zero]
  have hm : |-σ| ≤ σ-0 := by rwa [abs_neg]
  obtain ⟨A,hA,ha⟩ := one_directional_estimate P p M hM σ σ hp hPosDir
  obtain ⟨B,hB,hb⟩ := one_directional_estimate P p M hM σ (-σ) hm hNegDir
  refine ⟨(1+|σ|)*(A+B)+1,by positivity,?_⟩
  intro x
  refine (growing_norm_le_two_directional P p σ hp hm x).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (ha x) (hb x))
    (show 0 ≤ 1+|σ| by positivity)).trans ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_norm_le_two_directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms growing_norm_le_two_directional

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_lower_of_two_directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms growing_lower_of_two_directional

end JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology ContDiff
namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm
open Floer NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν

variable [CompleteSpace E]
variable (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A full signed gap gives the original growing inverse at the
retained rate. We continue isomorphisms in the literal varying
weight spaces by local charts, without ever reducing that rate. -/
theorem growing_isInvertible_of_directional_interval
    (M : Symbol) (hM : ∀ᵐ z ∂ν, ∀ v : E, M z (0,v,0) = v)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 P p (stripDirectionalSymbol M a)).IsInvertible) :
    (stripJetOperator δ P p M).IsInvertible := by
  let D := fun σ : ℝ ↦ stripJetOperator σ P p M
  let S := {σ : ℝ | (D σ).IsInvertible}
  have hchart (σ t : ℝ) :
      t ∈ S ↔ (D σ - stripWeightCorrection σ (t-σ) P p).IsInvertible :=
    isInvertible_weightChart_iff (D t) (D σ - stripWeightCorrection σ (t-σ) P p)
      (stripWeightGauge t σ P p) (stripWeightTargetGauge (V := E) (t-σ) p)
      (stripJetOperator_weightGauge t σ P p M hM)
  have hdist (σ t : ℝ) :
      dist (D σ - stripWeightCorrection σ (t-σ) P p) (D σ) ≤ dist t σ := by
    rw [dist_eq_norm,Real.dist_eq,
      show D σ - stripWeightCorrection σ (t-σ) P p - D σ =
        -stripWeightCorrection σ (t-σ) P p by abel,norm_neg]
    exact norm_stripWeightCorrection_le _ _ _ _
  have ho : IsOpen S := by
    apply Metric.isOpen_iff.2
    intro σ hσ
    letI : CompleteSpace (StripW1p σ P p) := Submodule.topologicalClosure.completeSpace _
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible
        (𝕜 := ℝ) (E := StripW1p σ P p) (F := StripLp (E := E) p)) (D σ) hσ
    refine ⟨r,hr,?_⟩
    intro t ht
    exact (hchart σ t).2 (hball (Metric.mem_ball.2 ((hdist σ t).trans_lt (Metric.mem_ball.1 ht))))
  have hz : 0 ∈ S := by
    have hm : stripDirectionalSymbol M 0 = M := by
      apply Lp.ext
      filter_upwards [stripDirectionalSymbol_ae M 0] with z hz
      apply ContinuousLinearMap.ext
      intro w
      rw [hz,zero_smul,sub_zero]
    have h := hs 0 (by rwa [abs_zero])
    rw [hm] at h
    exact h
  have hc : closure S ∩ Icc 0 δ ⊆ S := by
    rintro σ ⟨hc,hσ⟩
    letI : CompleteSpace (StripW1p σ P p) := Submodule.topologicalClosure.completeSpace _
    have hp : |σ| ≤ δ := by rw [abs_of_nonneg hσ.1]; exact hσ.2
    obtain ⟨C,hC,h⟩ := growing_lower_of_two_directional P p M hM hσ.1
      (hs σ hp) (hs (-σ) (by rwa [abs_neg]))
    refine isInvertible_of_closure_and_lower (D σ) ?_ hC h
    apply Metric.mem_closure_iff.2
    intro r hr
    obtain ⟨t,ht,ht'⟩ := Metric.mem_closure_iff.mp hc r hr
    refine ⟨D σ - stripWeightCorrection σ (t-σ) P p, (hchart σ t).1 ht, ?_⟩
    rw [dist_comm]
    exact (hdist σ t).trans_lt ((dist_comm t σ).trans_lt ht')
  have hint : (Icc 0 δ ∩ S).Nonempty := ⟨0,⟨le_rfl,hδ⟩,hz⟩
  exact (isPreconnected_Icc.subset_of_closure_inter_subset ho hint hc)
    (show δ ∈ Icc 0 δ from ⟨hδ,le_rfl⟩)

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_isInvertible_of_directional_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms growing_isInvertible_of_directional_interval

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
