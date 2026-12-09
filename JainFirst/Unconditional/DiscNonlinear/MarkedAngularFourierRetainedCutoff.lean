module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A single explicit proof cutoff for both signed marked-neck Fourier estimates.
The retained radius is R/2 in the original centered radial coordinate.
There is no assertion about the existence of the selected physical gauge. -/

@[expose] public noncomputable section
open Real MeasureTheory Set
open scoped Interval
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

def proofClip (z:ℝ) := min 1 (max 0 z)
def proofSlope (z:ℝ) := 6*proofClip z*(1-proofClip z)
def proofRise (s:ℝ) := ∫ z in (0:ℝ)..s, proofSlope z

private theorem proofSlopeContinuous : Continuous proofSlope := by
  unfold proofSlope proofClip
  fun_prop

private theorem proofSlopeLeft {z:ℝ} (hz:z≤0) : proofSlope z=0 := by
  simp [proofSlope,proofClip,max_eq_left hz]

private theorem proofSlopeRight {z:ℝ} (hz:1≤z) : proofSlope z=0 := by
  have hc : 1≤max 0 z := hz.trans (le_max_right _ _)
  simp [proofSlope,proofClip,min_eq_left hc]

private theorem proofSlopeRange (z:ℝ) : 0≤proofSlope z ∧ proofSlope z≤3/2 := by
  have h0 : 0≤proofClip z := le_min (by norm_num) (le_max_left _ _)
  have h1 : proofClip z≤1 := min_le_left _ _
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)
  · unfold proofSlope
    nlinarith [sq_nonneg (2*proofClip z-1)]

private theorem proofRiseDerivative (s:ℝ) : HasDerivAt proofRise (proofSlope s) s :=
  intervalIntegral.integral_hasDerivAt_right (proofSlopeContinuous.intervalIntegrable _ _)
    proofSlopeContinuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    proofSlopeContinuous.continuousAt

private theorem proofSlopeUnit : (∫ z in (0:ℝ)..1, proofSlope z)=1 := by
  let p:=fun t:ℝ=>3*t^2-2*t^3
  calc
    _ = p 1-p 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
        have hc : proofClip t=t := by
          simp only [proofClip,max_eq_right ht.1,min_eq_right ht.2]
        have hd:=(((hasDerivAt_id' t).fun_pow 2).const_mul (3:ℝ)).sub
          (((hasDerivAt_id' t).fun_pow 3).const_mul (2:ℝ))
        apply hd.congr_deriv
        unfold proofSlope
        rw [hc]
        ring
      · exact proofSlopeContinuous.intervalIntegrable _ _
    _ = 1 := by norm_num [p]

private theorem proofRiseLeft {s:ℝ} (hs:s≤0) : proofRise s=0 := by
  calc
    _ = ∫ _ in (0:ℝ)..s, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hs] at ht
      exact proofSlopeLeft ht.2
    _ = 0 := by simp

private theorem proofRiseRight {s:ℝ} (hs:1≤s) : proofRise s=1 := by
  have tail : (∫ z in (1:ℝ)..s,proofSlope z)=0 := by
    calc
      _ = ∫ _ in (1:ℝ)..s, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs] at ht
        exact proofSlopeRight ht.1
      _ = 0 := by simp
  calc
    _ = (∫ z in (0:ℝ)..1,proofSlope z)+(∫ z in (1:ℝ)..s,proofSlope z) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (proofSlopeContinuous.intervalIntegrable 0 1)
        (proofSlopeContinuous.intervalIntegrable 1 s)).symm
    _ = 1 := by rw [proofSlopeUnit,tail,add_zero]

private theorem proofRiseRange (s:ℝ) : 0≤proofRise s ∧ proofRise s≤1 := by
  by_cases h0:s≤0
  · rw [proofRiseLeft h0]; norm_num
  by_cases h1:1≤s
  · rw [proofRiseRight h1]; norm_num
  have hm : Monotone proofRise := monotone_of_deriv_nonneg
    (fun x=>(proofRiseDerivative x).differentiableAt)
    (fun x=>by rw [(proofRiseDerivative x).deriv]; exact (proofSlopeRange x).1)
  have lo:=hm (le_of_not_ge h0)
  have hi:=hm (le_of_not_ge h1)
  rw [proofRiseLeft (s:=0) le_rfl] at lo
  rw [proofRiseRight (s:=1) le_rfl] at hi
  exact ⟨lo,hi⟩

def proofEndArg (L x:ℝ) := (4/3:ℝ)*(L-1/4+x)

/-- Both end ramps use the same physical centered x and the same L.
Their transition bands have width 3/4; beyond L-1/4 the cutoff is zero. -/
def markedAngularProofCutoff (L x:ℝ) : ℝ :=
  proofRise (proofEndArg L x)+proofRise (proofEndArg L (-x))-1

/-- Literal derivative in x (not a derivative in normalized x/R). -/
def markedAngularProofCutoffDeriv (L x:ℝ) : ℝ :=
  (4/3:ℝ)*(proofSlope (proofEndArg L x)-proofSlope (proofEndArg L (-x)))

private theorem proofCutDerivative (L x:ℝ) :
    HasDerivAt (markedAngularProofCutoff L) (markedAngularProofCutoffDeriv L x) x := by
  have up : HasDerivAt (proofEndArg L) (4/3:ℝ) x := by
    change HasDerivAt (fun z:ℝ => (4/3:ℝ)*(L-1/4+z)) (4/3:ℝ) x
    exact (((hasDerivAt_id' x).const_add (L-1/4)).const_mul (4/3:ℝ)).congr_deriv
      (mul_one _)
  have dn : HasDerivAt (fun z=>proofEndArg L (-z)) (-(4/3:ℝ)) x := by
    change HasDerivAt (fun z:ℝ => (4/3:ℝ)*(L-1/4+(-z))) (-(4/3:ℝ)) x
    have hn : HasDerivAt (fun z:ℝ => -z) (-1) x := (hasDerivAt_id' x).fun_neg
    exact ((hn.const_add (L-1/4)).const_mul (4/3:ℝ)).congr_deriv (by ring)
  have hu : HasDerivAt (fun z:ℝ => proofRise (proofEndArg L z))
      (proofSlope (proofEndArg L x)*(4/3:ℝ)) x := (proofRiseDerivative _).comp x up
  have hd : HasDerivAt (fun z:ℝ => proofRise (proofEndArg L (-z)))
      (proofSlope (proofEndArg L (-x))*(-(4/3:ℝ))) x := (proofRiseDerivative _).comp x dn
  change HasDerivAt (fun z:ℝ => proofRise (proofEndArg L z)+proofRise (proofEndArg L (-z))-1)
    ((4/3:ℝ)*(proofSlope (proofEndArg L x)-proofSlope (proofEndArg L (-x)))) x
  exact ((hu.fun_add hd).sub_const 1).congr_deriv (by ring)

/-- The actual L=R/2 supplies a single C¹ cutoff with all cutoff/compact
hypotheses of the reflected centre and inner-window estimates. Its endpoint
values are zero, but no such boundary condition is imposed on the field. -/
theorem markedAngular_retained_two_ended_proof_cutoff {R:ℝ} (hL:2≤R/2) :
    let L:=R/2
    let χ:=markedAngularProofCutoff L
    let dχ:=markedAngularProofCutoffDeriv L
    ContDiff ℝ 1 χ ∧ (∀ x, HasDerivAt χ (dχ x) x) ∧ Continuous dχ ∧
    χ 0=1 ∧ χ (-L)=0 ∧ χ L=0 ∧
    (∀ x, |χ x|≤1 ∧ |dχ x|≤2) ∧
    (∀ x, |x|≤L-1 → χ x=1 ∧ dχ x=0) ∧
    (∀ x, L-1/4≤|x| → χ x=0 ∧ dχ x=0) ∧ (∀ x, 0≤χ x) := by
  let L:=R/2
  have h2 : 2≤L := hL
  have cont : Continuous (markedAngularProofCutoffDeriv L) := by
    have hu : Continuous (proofEndArg L) := by unfold proofEndArg; fun_prop
    have hd : Continuous (fun x:ℝ=>proofEndArg L (-x)) := hu.comp continuous_neg
    exact continuous_const.mul ((proofSlopeContinuous.comp hu).sub (proofSlopeContinuous.comp hd))
  have smooth : ContDiff ℝ 1 (markedAngularProofCutoff L) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x=>(proofCutDerivative L x).differentiableAt,?_⟩
    have eq : deriv (markedAngularProofCutoff L)=markedAngularProofCutoffDeriv L :=
      funext fun x=>(proofCutDerivative L x).deriv
    rw [eq]
    exact cont
  have plateau (x:ℝ) (hx:|x|≤L-1) :
      markedAngularProofCutoff L x=1 ∧ markedAngularProofCutoffDeriv L x=0 := by
    have a : 1≤proofEndArg L x := by dsimp [proofEndArg]; linarith [(abs_le.mp hx).1]
    have b : 1≤proofEndArg L (-x) := by dsimp [proofEndArg]; linarith [(abs_le.mp hx).2]
    simp [markedAngularProofCutoff,markedAngularProofCutoffDeriv,
      proofRiseRight a,proofRiseRight b,proofSlopeRight a,proofSlopeRight b]
  have exterior (x:ℝ) (hx:L-1/4≤|x|) :
      markedAngularProofCutoff L x=0 ∧ markedAngularProofCutoffDeriv L x=0 := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp] at hx
      have a : 1≤proofEndArg L x := by dsimp [proofEndArg]; linarith
      have b : proofEndArg L (-x)≤0 := by dsimp [proofEndArg]; linarith
      simp [markedAngularProofCutoff,markedAngularProofCutoffDeriv,
        proofRiseRight a,proofRiseLeft b,proofSlopeRight a,proofSlopeLeft b]
    · rw [abs_of_nonpos hn] at hx
      have a : proofEndArg L x≤0 := by dsimp [proofEndArg]; linarith
      have b : 1≤proofEndArg L (-x) := by dsimp [proofEndArg]; linarith
      simp [markedAngularProofCutoff,markedAngularProofCutoffDeriv,
        proofRiseLeft a,proofRiseRight b,proofSlopeLeft a,proofSlopeRight b]
  have bounds (x:ℝ) : 0≤markedAngularProofCutoff L x ∧
      |markedAngularProofCutoff L x|≤1 ∧ |markedAngularProofCutoffDeriv L x|≤2 := by
    have vu:=proofRiseRange (proofEndArg L x)
    have vd:=proofRiseRange (proofEndArg L (-x))
    have du:=proofSlopeRange (proofEndArg L x)
    have dd:=proofSlopeRange (proofEndArg L (-x))
    have sat : 1≤proofEndArg L x ∨ 1≤proofEndArg L (-x) := by
      rcases le_total 0 x with hp|hn
      · left; dsimp [proofEndArg]; linarith
      · right; dsimp [proofEndArg]; linarith
    have vu' : 0≤markedAngularProofCutoff L x ∧ markedAngularProofCutoff L x≤1 := by
      unfold markedAngularProofCutoff
      rcases sat with h|h
      · rw [proofRiseRight h]; exact ⟨by linarith [vd.1],by linarith [vd.2]⟩
      · rw [proofRiseRight h]; exact ⟨by linarith [vu.1],by linarith [vu.2]⟩
    refine ⟨vu'.1,(abs_of_nonneg vu'.1).trans_le vu'.2,?_⟩
    unfold markedAngularProofCutoffDeriv
    exact abs_le.mpr ⟨by linarith [du.1,dd.2],by linarith [du.2,dd.1]⟩
  have hl : 0≤L := by linarith
  refine ⟨smooth,proofCutDerivative L,cont,(plateau 0 (by rw [abs_zero]; linarith)).1,
    (exterior (-L) ?_).1,(exterior L ?_).1,fun x=>(bounds x).2,plateau,exterior,fun x=>(bounds x).1⟩
  · rw [abs_neg,abs_of_nonneg hl]; linarith
  · rw [abs_of_nonneg hl]; linarith

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_retained_two_ended_proof_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_retained_two_ended_proof_cutoff
