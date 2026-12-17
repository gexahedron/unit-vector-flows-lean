module

public import JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-! The end edges enter the preceding and following open boundary sides. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.Floer.StableStrip

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

private theorem phase_add (θ η : ℝ) : phase (θ + η) = phase θ * phase η := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_sub (θ η : ℝ) : phase (θ - η) = phase θ / phase η := by
  simp only [phase, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private theorem neg_toDisc_real_phase (x : ℝ) :
    -toDisc (x : ℂ) = phase (2 * Real.arctan x) := by
  have hplus : (1 : ℂ) + (x : ℂ) * I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have hminus : (1 : ℂ) - (x : ℂ) * I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  let R := (1 + (x : ℂ) * I) / (1 - (x : ℂ) * I)
  have hphase : phase (2 * Real.arctan x) = R := by
    rw [phase, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_arctan, Complex.arctan]
    change Complex.exp (2 * (-I / 2 * Complex.log R) * I) = R
    rw [show (2 : ℂ) * (-I / 2 * Complex.log R) * I = Complex.log R by
      calc
        _ = -(I * I) * Complex.log R := by ring
        _ = _ := by simp [Complex.I_mul_I],
      Complex.exp_log (div_ne_zero hplus hminus)]
  rw [hphase, toDisc, ← neg_div]
  apply (div_eq_div_iff (add_I_ne_zero_of_im_nonneg (by simp)) hminus).2
  linear_combination -2 * (x : ℂ) * Complex.I_sq

private theorem stripExp_edge_zero (s : ℝ) :
    stripExp s 0 = -((Real.exp (-Real.pi * s) : ℝ) : ℂ) := by
  have harg : -(Real.pi : ℂ) * stripPoint s 0 = ((-Real.pi * s : ℝ) : ℂ) := by
    simp [stripPoint, Complex.ofReal_mul]
  rw [stripExp, harg, ← Complex.ofReal_exp]

private theorem stripExp_edge_one (s : ℝ) :
    stripExp s 1 = (Real.exp (-Real.pi * s) : ℂ) := by
  have harg : -(Real.pi : ℂ) * stripPoint s 1 =
      ((-Real.pi * s : ℝ) : ℂ) - (Real.pi : ℂ) * I := by
    push_cast
    simp only [stripPoint, Complex.ofReal_one, one_mul]
    ring
  rw [stripExp, harg, Complex.exp_sub, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, div_neg,
    div_one, neg_neg]

private def edgeDeviation {n : ℕ} (d : PolygonDomain n) (s : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (-Real.pi * (s + stableEndCutoff d)))

private theorem edgeDeviation_pos {n : ℕ} (d : PolygonDomain n) (s : ℝ) :
    0 < edgeDeviation d s :=
  mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))

private theorem edgeDeviation_lt_gap {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {s : ℝ} (hs : 0 ≤ s) : edgeDeviation d s < angularGap d i := by
  have he : Real.exp (-Real.pi * (s + stableEndCutoff d)) ≤ stableEndRadius d := by
    rw [← exp_neg_stableEndCutoff d]
    apply Real.exp_le_exp.mpr
    nlinarith only [Real.pi_pos, hs]
  have ha := Real.arctan_le_self (Real.exp_pos (-Real.pi * (s + stableEndCutoff d))).le
  unfold edgeDeviation
  linarith [stableEndRadius_le_angularGap d i, angularGap_pos d i]

private theorem input_edge_before_eq {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (s : ℝ) :
    -d.puncture i * fullStripChart (s + stableEndCutoff d, 0) =
      phase (d.angle i - edgeDeviation d s) := by
  rw [fullStripChart, stripExp_edge_zero, neg_mul, neg_mul_eq_mul_neg, ← Complex.ofReal_neg,
    neg_toDisc_real_phase, Real.arctan_neg]
  change phase (d.angle i) *
      phase (2 * -Real.arctan (Real.exp (-Real.pi * (s + stableEndCutoff d)))) = _
  rw [← phase_add]
  congr 1
  unfold edgeDeviation
  ring

private theorem input_edge_after_eq {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (s : ℝ) :
    -d.puncture i * fullStripChart (s + stableEndCutoff d, 1) =
      phase (d.angle i + edgeDeviation d s) := by
  rw [fullStripChart, stripExp_edge_one, neg_mul, neg_mul_eq_mul_neg, neg_toDisc_real_phase]
  exact (phase_add (d.angle i) (edgeDeviation d s)).symm

private theorem input_edge_before {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {s : ℝ} (hs : 0 ≤ s) :
    -d.puncture i * fullStripChart (s + stableEndCutoff d, 0) ∈ d.side i := by
  refine ⟨d.angle i - edgeDeviation d s, ?_, (input_edge_before_eq d i s).symm⟩
  have hlo := edgeDeviation_lt_gap d i hs
  have hhi := edgeDeviation_pos d s
  change previousAngle d i < d.angle i - edgeDeviation d s ∧
    d.angle i - edgeDeviation d s < d.angle i
  unfold angularGap at hlo
  exact ⟨by linarith, by linarith⟩

private theorem previousAngle_finRotate {n : ℕ} (d : PolygonDomain n) {i : Fin (n + 1)}
    (hi : i ≠ Fin.last n) : previousAngle d (finRotate (n + 1) i) = d.angle i := by
  have hrot := coe_finRotate_of_ne_last hi
  have hnonzero : (finRotate (n + 1) i).val ≠ 0 := by omega
  unfold previousAngle
  rw [ite_eq_right hnonzero]
  apply congrArg d.angle
  apply Fin.ext
  change (finRotate (n + 1) i).val - 1 = i.val
  rw [hrot, Nat.add_sub_cancel]

private theorem input_edge_after {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {s : ℝ} (hs : 0 ≤ s) :
    -d.puncture i * fullStripChart (s + stableEndCutoff d, 1) ∈ d.side (finRotate (n + 1) i) := by
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last]
    have hlo := edgeDeviation_pos d s
    have hhi := edgeDeviation_lt_gap d 0 hs
    change edgeDeviation d s < d.angle 0 - (d.angle (Fin.last n) - 2 * Real.pi) at hhi
    refine ⟨d.angle (Fin.last n) + edgeDeviation d s - 2 * Real.pi, ?_, ?_⟩
    · change d.angle (Fin.last n) - 2 * Real.pi <
        d.angle (Fin.last n) + edgeDeviation d s - 2 * Real.pi ∧
        d.angle (Fin.last n) + edgeDeviation d s - 2 * Real.pi < d.angle 0
      exact ⟨by linarith, by linarith⟩
    · rw [input_edge_after_eq]
      change phase (_ - _) = _
      have hperiod : phase (2 * Real.pi) = 1 := by
        simpa only [phase, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
      rw [phase_sub, hperiod, div_one]
  · have hlo := edgeDeviation_pos d s
    have hhi := edgeDeviation_lt_gap d (finRotate (n + 1) i) hs
    rw [angularGap, previousAngle_finRotate d hi] at hhi
    refine ⟨d.angle i + edgeDeviation d s, ?_, (input_edge_after_eq d i s).symm⟩
    change previousAngle d (finRotate (n + 1) i) < d.angle i + edgeDeviation d s ∧
      d.angle i + edgeDeviation d s < d.angle (finRotate (n + 1) i)
    rw [previousAngle_finRotate d hi]
    exact ⟨by linarith, by linarith⟩

/-- Both edges land on the appropriate labelled open sides. At the output
the chord runs from the following side to the preceding side. -/
theorem stableEndChart_boundarySides {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {s : ℝ} (hs : (s, 0) ∈ endHalfStrip (decide (i = 0))) :
    (stableEndChart d i).toFun (s, 0) ∈ d.side (if i = 0 then finRotate (n + 1) i else i) ∧
    (stableEndChart d i).toFun (s, 1) ∈ d.side (if i = 0 then i else finRotate (n + 1) i) := by
  by_cases hi : i = 0
  · have hlen : 0 ≤ -s := by
      have h : s ≤ 0 := by simpa [hi] using hs.1
      exact neg_nonneg.mpr h
    rw [ite_eq_left hi, ite_eq_left hi, stableEndChart_apply, stableEndChart_apply]
    simpa [rectifiedPair, hi] using
      And.intro (input_edge_after d i hlen) (input_edge_before d i hlen)
  · have hlen : 0 ≤ s := by simpa [hi] using hs.1
    rw [ite_eq_right hi, ite_eq_right hi, stableEndChart_apply, stableEndChart_apply]
    simpa [rectifiedPair, hi] using
      And.intro (input_edge_before d i hlen) (input_edge_after d i hlen)

/-- The conformal differential is nonzero at every interior point of the end. -/
theorem stableEndChart_fderiv_ne_zero {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip (decide (i = 0)))) :
    fderiv ℝ (stableEndChart d i).toFun p (1, 0) ≠ 0 := by
  let L := Complex.equivRealProdCLM
  let x := L.symm p
  let S : Set ℂ := L ⁻¹' endHalfStrip (decide (i = 0))
  let F := endComplex (d.puncture i) (stableEndCutoff d) (decide (i = 0))
  have hF : AnalyticAt ℂ F x := analyticAt_endComplex _ _ _ (interior_subset hp).2
  have hL : Tendsto L (𝓝 x) (𝓝 p) := by
    simpa only [x, ContinuousLinearEquiv.apply_symm_apply] using
      (L.continuous.continuousAt (x := x)).tendsto
  have hS : S ∈ 𝓝 x := hL.eventually (mem_interior_iff_mem_nhds.mp hp)
  have hInjective : InjOn F S := by
    intro z hz w hw h
    apply L.injective
    apply (stableEndChart d i).inj hz hw
    change F (L.symm (L z)) = F (L.symm (L w))
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hderiv := (exists_injOn_nhds_iff_deriv_ne_zero hF).mp ⟨S, hS, hInjective⟩
  have hd := (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
    L.symm.hasFDerivAt
  change fderiv ℝ (F ∘ L.symm) p (1, 0) ≠ 0
  rw [hd.fderiv]
  simpa [L, ContinuousLinearMap.comp_apply, Complex.equivRealProdCLM_symm_apply, smul_eq_mul] using hderiv

end JainFirst.Floer.StableStrip
