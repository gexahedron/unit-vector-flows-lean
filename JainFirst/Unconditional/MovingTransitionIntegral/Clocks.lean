module

public import JainFirst.Unconditional.MovingTransitionIntegral.Chain
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! Physical clocks and exact cylindrical ends in both orientations. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.MovingTransitionIntegral

open Floer Floer.FixedTransition Floer.PlanarGraphContinuation
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Plane" => ℝ × ℝ
local notation "PathM" => C(ChordInterval, M)
local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯


open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuationCurvature Pairwise.NativeCylindricalSelectedComparison

local notation "Λ" => HilbertParameters

def side (d : Bool) : ℝ := if d then 0 else 1

def single (d : Bool) (s : ℝ) : ℝ := movingBoundaryClock d (stripParameter s)

def roundClock (d : Bool) (T s : ℝ) : ℝ := compactClock d T (stripParameter s)

theorem smooth_single (d : Bool) : ContDiff ℝ 1 (single d) :=
  (contDiff_movingBoundaryClock_stripParameter d).of_le (by simp)

theorem single_ends (d : Bool) : ClockEnds (single d) 1 (side d) (side (!d)) := by
  constructor
  · intro s hs
    exact movingBoundaryClock_nonpos d (by linarith : s ≤ 0)
  intro s hs
  rw [single,movingBoundaryClock_one_le d hs.le]
  cases d <;> rfl

theorem smooth_round (d : Bool) (T : ℝ) : ContDiff ℝ 1 (roundClock d T) :=
  ((contDiff_compactClock_stripParameter d).comp
    (contDiff_const.prodMk contDiff_id)).of_le (by simp)

theorem round_ends (d : Bool) {T R : ℝ} (hT : 0 ≤ T) (hR : T + 1 ≤ R) :
    ClockEnds (roundClock d T) R (side d) (side d) := by
  constructor
  · intro s hs
    rw [roundClock,compactClock_stripParameter,clock_negative_tail hT (by linarith : s ≤ -T)]
    cases d <;> norm_num [side]
  intro s hs
  rw [roundClock,compactClock_stripParameter,clock_positive_tail hT (hR.trans hs.le)]
  cases d <;> norm_num [side]

theorem round_derivative (d : Bool) (T s : ℝ) :
    deriv (roundClock d T) s =
      deriv (single d) (s + T) + deriv (single (!d)) (s + -T) := by
  have he : roundClock d T =
      fun r ↦ single d (r + T) + single (!d) (r + -T) - side (!d) := by
    funext r
    simp only [roundClock,compactClock_stripParameter,clock_apply,single,
      movingBoundaryClock_stripParameter,side,sub_eq_add_neg]
    cases d <;> simp <;> ring
  have hp := ((smooth_single d).differentiable (by simp) (s+T)).hasDerivAt.comp s
    ((hasDerivAt_id s).add_const T)
  have hm := ((smooth_single (!d)).differentiable (by simp) (s+ -T)).hasDerivAt.comp s
    ((hasDerivAt_id s).add_const (-T))
  rw [he]
  simpa only [Function.comp_def,id_eq,mul_one,Pi.add_apply] using ((hp.add hm).sub_const (side (!d))).deriv

theorem continuous_round_derivative (d : Bool) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (roundClock d p.1) p.2) := by
  simp only [round_derivative]
  exact (((smooth_single d).continuous_deriv le_rfl).comp
    (continuous_snd.add continuous_fst)).add
    (((smooth_single (!d)).continuous_deriv le_rfl).comp
      (continuous_snd.add continuous_fst.neg))

variable {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

theorem single_leg (d : Bool) :
    Leg A (Kfirst.data bfirst) (single d) (side d) (side (!d)) :=
  ⟨smooth_single d,1,single_ends d,Kfirst.cylindricalEnds bfirst⟩

theorem round_leg (d : Bool) {T : ℝ} (hT : 0 ≤ T) :
    Leg A (translatedData Kfirst Ksecond bfirst bsecond T c) (roundClock d T) (side d) (side d) :=
  ⟨smooth_round d T,T+1,round_ends d hT le_rfl,
    translatedData_cylindricalEnds Kfirst Ksecond bfirst bsecond hT c⟩


end JainFirst.Unconditional.MovingTransitionIntegral
