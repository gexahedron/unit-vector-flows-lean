module

public import JainFirst.Unconditional.MovingEndInverse.Test
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! A compactly supported physical phase sees precisely the uncut translated vector in its own frame. -/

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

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

omit [CompleteSpace V] in
theorem PhaseFrame.insert (hδ : 0 ≤ δ) (K : InteriorPhaseTest V)
    (a : ℝ) (g : PhaseFrame V) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hb : ∀ z : Point, z+(a,0) ∈ tsupport K.cutoff → ∀ w, g.read z (b.toFun z w) = w)
    (b₀ : StripFibreMap (shiftedStripPlanes P a) (shiftedStripPlanes P a))
    (h₀ : ∀ z, b₀.toFun z = ContinuousLinearMap.id ℝ V)
    (x : StripW1p 0 P 4) :
    pulledPhase (stripWeightGauge δ 0 Q 4) (g.test K hδ a)
      (nativeFibrePatch 4 a b x) =
    pulledPhase (stripWeightGauge δ 0 (shiftedStripPlanes P a) 4)
      (K.sourceFunctional hδ a (ContinuousLinearEquiv.refl ℝ V))
      (nativeFibrePatch 4 a b₀ x) := by
  let w := translateStripSource P a 4 x
  let y := b.sourceMap 0 4 w
  let u := stripWeightGauge 0 δ Q 4 y
  let y₀ := b₀.sourceMap 0 4 w
  let u₀ := stripWeightGauge 0 δ (shiftedStripPlanes P a) 4 y₀
  change g.test K hδ a u = K.ambientFunctional δ hδ a (ContinuousLinearEquiv.refl ℝ V) u₀.val
  rw [g.test_apply,K.ambientFunctional_apply]
  apply integral_congr_ae
  filter_upwards [stripWeightGauge_ae 0 δ Q 4 y,
    stripWeightGauge_ae 0 δ (shiftedStripPlanes P a) 4 y₀,
    b.sourceMap_value_ae 0 4 w,b₀.sourceMap_value_ae 0 4 w,
    stripGrowingValueL_ae 0 Q 4 y,stripGrowingValueL_ae 0 (shiftedStripPlanes P a) 4 y₀]
    with z hu hu₀ ha ha₀ he he₀
  by_cases hs : z+(a,0) ∈ tsupport K.cutoff
  · have hU := congrArg Prod.fst hu
    have hU₀ := congrArg Prod.fst hu₀
    let d := Real.exp ((0-δ) * (Real.sqrt (z.1^2+1)-|z.1|))
    change (u.val z).1 = d • (y.val z).1 at hU
    change (u₀.val z).1 = d • (y₀.val z).1 at hU₀
    rw [he] at ha
    rw [he₀,h₀] at ha₀
    rw [hU,hU₀,ha,ha₀,map_smul,hb z hs]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hs]

omit [CompleteSpace V] in
theorem PhaseFrame.off_support (hδ : 0 ≤ δ) (K : InteriorPhaseTest V) (a a' : ℝ)
    (g : PhaseFrame V) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hDisjoint : ∀ z : Point, z + (a',0) ∈ tsupport K.cutoff → b.toFun z = 0)
    (x : StripW1p 0 P 4) :
    pulledPhase (stripWeightGauge δ 0 Q 4) (g.test K hδ a')
      (nativeFibrePatch 4 a b x) = 0 := by
  let w := translateStripSource P a 4 x
  let u₀ := b.sourceMap 0 4 w
  let u := stripWeightGauge 0 δ Q 4 u₀
  change g.test K hδ a' u = 0
  rw [g.test_apply]
  have hEq : (fun z : Point ↦ K.cutoff (z + (a',0)) *
      (Real.exp (-δ * |z.1|) * K.covector (g.read z ((u.val z).1)))) =ᵐ[ν]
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


end JainFirst.Native.StripAnalysis
