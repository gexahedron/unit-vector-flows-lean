module

public import JainFirst.Unconditional.MovingEndInverse.Ordinary
public import JainFirst.Unconditional.MovingEndInverse.Weighted
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! The actual compact phase ignores the two other insertions. Its signed orbit is a kernel vector. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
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


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

theorem signed_orbit (v : StripW1p δ P 4) (A : Symbol)
    (hA : ∀ᵐ z ∂ν, ∀ w : V, A z (0,w,0) = w)
    (h : stripJetOperator δ P 4 A v = 0)
    (α : ℝ) (hα : |α| ≤ δ) :
    stripJetOperator 0 P 4 (stripDirectionalSymbol A α) (physicalDirectionalSource v α hα) = 0 := by
  have hh : |α| ≤ δ-0 := by simpa only [sub_zero] using hα
  have hr := DFunLike.congr_fun (stripJetOperator_directional δ 0 α hh P 4 A hA) v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h,map_zero] at hr
  exact hr

theorem inserted_phase_zero (hδ : 0 ≤ δ) (K : InteriorPhaseTest V) (a a' : ℝ)
    (e : V ≃L[ℝ] V) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hDisjoint : ∀ z : Point, z + (a',0) ∈ tsupport K.cutoff → b.toFun z = 0)
    (x : StripW1p 0 P 4) :
    pulledPhase (stripWeightGauge δ 0 Q 4) (K.sourceFunctional hδ a' e)
      (nativeFibrePatch 4 a b x) = 0 := by
  let w := translateStripSource P a 4 x
  let u₀ := b.sourceMap 0 4 w
  let u := stripWeightGauge 0 δ Q 4 u₀
  change K.ambientFunctional δ hδ a' e u.val = 0
  rw [K.ambientFunctional_apply]
  have hEq : (fun z : Point ↦ K.cutoff (z + (a',0)) *
      (Real.exp (-δ * |z.1|) * K.covector (e ((u.val z).1)))) =ᵐ[ν]
      (0 : Point → ℝ) := by
    filter_upwards [stripWeightGauge_ae 0 δ Q 4 u₀,
      b.sourceMap_value_ae 0 4 w,stripGrowingValueL_ae 0 Q 4 u₀] with z hu hb h₀
    by_cases hs : z + (a',0) ∈ tsupport K.cutoff
    · have hU := congrArg Prod.fst hu
      change (u.val z).1 =
        Real.exp ((0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|)) • (u₀.val z).1 at hU
      rw [h₀,hDisjoint z hs] at hb
      simp [hU,hb]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  exact (integral_congr_ae hEq).trans (integral_zero' _ _)

theorem scaled_inserted_phase_bound (hδ : 0 ≤ δ) (K : InteriorPhaseTest V)
    {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ B > (0 : ℝ), ∀ (P Q : Planes) (a : ℝ) (e : V ≃L[ℝ] V)
      (b : StripFibreMap (shiftedStripPlanes P a) Q), ‖e.toContinuousLinearMap‖ ≤ M →
      ‖b.sourceMap 0 4‖ ≤ H →
      ‖Real.exp (δ * |a|) • (pulledPhase (stripWeightGauge δ 0 Q 4)
        (K.sourceFunctional hδ a e)).comp (nativeFibrePatch 4 a b)‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := K.exists_uniform_neckScaled_source_bound_of_norm_le δ hδ M hM
  let D := Real.exp |δ| * (1+|δ|)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C * (D * H) + 1,by positivity,?_⟩
  intro P Q a e b he hb
  let L : StripW1p δ Q 4 →L[ℝ] ℝ := K.sourceFunctional hδ a e
  let G := (stripWeightGauge 0 δ Q 4).toContinuousLinearMap
  have hg : ‖G‖ ≤ D := by
    simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ Q 4
  have hi := (norm_nativeFibrePatch_le 4 a b).trans hb
  change ‖(Real.exp (δ * |a|) • L).comp (G.comp (nativeFibrePatch 4 a b))‖ ≤ _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  exact mul_le_mul (h e a Q he)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hg hi (norm_nonneg _) hD.le))
    (norm_nonneg _) hC.le


end JainFirst.Native.StripAnalysis
