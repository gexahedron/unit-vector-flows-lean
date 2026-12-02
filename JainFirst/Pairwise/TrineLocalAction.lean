module

public import JainFirst.Pairwise.TrineScalarEndCoercivity
import all JainFirst.Pairwise.TrineScalarEndCoercivity
public import JainFirst.Pairwise.TrineConstantSection
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local nonlinear action estimates at the prescribed trine chords

The estimates in this file concern arbitrary smooth paths in a sufficiently
small coordinate ball. They require no exponentially weighted membership.
The linear coercivity is a genuine separated-boundary path inequality; the
nonlinear error is absorbed using the derivative of the actual balanced force.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "T" => Icc (0 : ℝ) 1

/-- The first-order slice residual, using the canonical closed-interval derivative. -/
def scalarNonlinearEndResidual (F : ℂ → ℂ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  I * derivWithin v T t + F (v t)

/-- The local symplectic slice action with its actual Hamiltonian correction. -/
def scalarHamiltonianEndAction (H : ℂ → ℝ) (v : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in T, (star (v t) * derivWithin v T t).im) +
    ∫ t in T, (H (v t) - H 0)

private theorem scalar_norm_add_sq_le (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y,
    sq_nonneg (‖x‖ - ‖y‖)]

/-- A small nonlinear error preserves the actual one-dimensional coercivity.
The hypothesis is the frozen linear path inequality, not a decay estimate. -/
theorem nonlinearEnd_valueSq_integral_le
    {a γ : ℝ} (hγ : 0 < γ) {F : ℂ → ℂ} (hF : Continuous F)
    {v : ℝ → ℂ} (hv : ContDiffOn ℝ 1 v T)
    (hgap : γ ^ 2 * (∫ t in T, ‖v t‖ ^ 2) ≤
      ∫ t in T, ‖I * derivWithin v T t + a • v t‖ ^ 2)
    (hsmall : ∀ t ∈ T, ‖F (v t) - a • v t‖ ≤ (γ / 2) * ‖v t‖) :
    (∫ t in T, ‖v t‖ ^ 2) ≤
      (4 / γ ^ 2) * ∫ t in T, ‖scalarNonlinearEndResidual F v t‖ ^ 2 := by
  let R := scalarNonlinearEndResidual F v
  let N := fun t ↦ F (v t) - a • v t
  let A := fun t ↦ I * derivWithin v T t + a • v t
  have hd : ContinuousOn (derivWithin v T) T :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hRc : ContinuousOn R T := (continuousOn_const.mul hd).add
    (hF.continuousOn.comp hv.continuousOn (mapsTo_univ _ _))
  have hNc : ContinuousOn N T :=
    (hF.continuousOn.comp hv.continuousOn (mapsTo_univ _ _)).sub
      (hv.continuousOn.const_smul a)
  have hAc : ContinuousOn A T :=
    (continuousOn_const.mul hd).add (hv.continuousOn.const_smul a)
  have hR2 : IntegrableOn (fun t ↦ ‖R t‖ ^ 2) T := by
    have h := (hRc.norm.pow 2).integrableOn_Icc (μ := volume)
    have he : ((fun t : ℝ ↦ ‖R t‖) ^ 2) = fun t ↦ ‖R t‖ ^ 2 := by
      funext t
      simp only [Pi.pow_apply]
    rw [he] at h
    exact h
  have hV2 : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) T := by
    have h := (hv.continuousOn.norm.pow 2).integrableOn_Icc (μ := volume)
    have he : ((fun t : ℝ ↦ ‖v t‖) ^ 2) = fun t ↦ ‖v t‖ ^ 2 := by
      funext t
      simp only [Pi.pow_apply]
    rw [he] at h
    exact h
  have hpoint (t : ℝ) (ht : t ∈ T) :
      ‖A t‖ ^ 2 ≤ 2 * ‖R t‖ ^ 2 + (γ ^ 2 / 2) * ‖v t‖ ^ 2 := by
    have he : A t = R t + -N t := by
      dsimp [A, R, N, scalarNonlinearEndResidual]
      abel
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hsmall t ht) 2
    rw [mul_pow, div_pow] at hn
    rw [he]
    have hb := scalar_norm_add_sq_le (R t) (-N t)
    rw [norm_neg] at hb
    have hn' : ‖N t‖ ^ 2 ≤ γ ^ 2 / 4 * ‖v t‖ ^ 2 := by
      simpa only [N, show (2 : ℝ) ^ 2 = 4 by norm_num] using hn
    nlinarith [hn']
  have hi := setIntegral_mono_on (μ := volume) (hAc.norm.pow 2).integrableOn_Icc
    (((hRc.norm.pow 2).const_mul 2).add
      ((hv.continuousOn.norm.pow 2).const_mul (γ ^ 2 / 2))).integrableOn_Icc
    measurableSet_Icc hpoint
  simp only [Pi.add_apply, Pi.pow_apply] at hi
  rw [integral_add (μ := volume.restrict T)
      (f := fun t ↦ 2 * ‖R t‖ ^ 2) (g := fun t ↦ (γ ^ 2 / 2) * ‖v t‖ ^ 2)
      (hR2.const_mul 2) (hV2.const_mul (γ ^ 2 / 2)),
    integral_const_mul, integral_const_mul] at hi
  have hpos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hpos).mpr
  nlinarith [hgap]

/-- A quadratic Hamiltonian bound and local force growth turn nonlinear
coercivity into the local action inequality used in the tail-energy argument. -/
theorem scalarHamiltonianEndAction_abs_le
    {F : ℂ → ℂ} (hF : Continuous F) {H : ℂ → ℝ} (hH : Continuous H)
    {v : ℝ → ℂ} (hv : ContDiffOn ℝ 1 v T)
    {B L K : ℝ} (_hB : 0 ≤ B) (_hL : 0 ≤ L) (hK : 0 ≤ K)
    (hvalue : (∫ t in T, ‖v t‖ ^ 2) ≤
      B * ∫ t in T, ‖scalarNonlinearEndResidual F v t‖ ^ 2)
    (hforce : ∀ t ∈ T, ‖F (v t)‖ ≤ L * ‖v t‖)
    (hham : ∀ t ∈ T, |H (v t) - H 0| ≤ K * ‖v t‖ ^ 2) :
    |scalarHamiltonianEndAction H v| ≤
      (1 / 2 + (1 / 4 + L ^ 2 / 2 + K) * B) *
        ∫ t in T, ‖scalarNonlinearEndResidual F v t‖ ^ 2 := by
  let R := scalarNonlinearEndResidual F v
  let d := derivWithin v T
  have hd : ContinuousOn d T :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hRc : ContinuousOn R T := (continuousOn_const.mul hd).add
    (hF.continuousOn.comp hv.continuousOn (mapsTo_univ _ _))
  have hFc : ContinuousOn (F ∘ v) T := hF.comp_continuousOn hv.continuousOn
  have harea : ContinuousOn (fun t ↦ (star (v t) * d t).im) T :=
    Complex.continuous_im.comp_continuousOn (hv.continuousOn.star.mul hd)
  have hhamc : ContinuousOn (fun t ↦ H (v t) - H 0) T :=
    (hH.comp_continuousOn hv.continuousOn).sub continuousOn_const
  have hbound (t : ℝ) (ht : t ∈ T) :
      (1 / 2 : ℝ) * |(star (v t) * d t).im| + |H (v t) - H 0| ≤
        (1 / 2 : ℝ) * ‖R t‖ ^ 2 + (1 / 4 + L ^ 2 / 2 + K) * ‖v t‖ ^ 2 := by
    have hn : ‖d t‖ ^ 2 ≤ 2 * ‖R t‖ ^ 2 + 2 * L ^ 2 * ‖v t‖ ^ 2 := by
      have he : I * d t = R t + -(F (v t)) := by
        dsimp [R, scalarNonlinearEndResidual, d]
        abel
      have h := scalar_norm_add_sq_le (R t) (-(F (v t)))
      rw [← he, norm_mul, norm_I, one_mul, norm_neg] at h
      have hf := pow_le_pow_left₀ (norm_nonneg _) (hforce t ht) 2
      rw [mul_pow] at hf
      nlinarith
    have ha : |(star (v t) * d t).im| ≤ ‖v t‖ * ‖d t‖ := by
      exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hm := hham t ht
    nlinarith [sq_nonneg (‖v t‖ - ‖d t‖)]
  have hInt := setIntegral_mono_on (μ := volume)
    ((harea.abs.const_mul (1 / 2 : ℝ)).add hhamc.abs).integrableOn_Icc
    (((hRc.norm.pow 2).const_mul (1 / 2 : ℝ)).add
      ((hv.continuousOn.norm.pow 2).const_mul (1 / 4 + L ^ 2 / 2 + K))).integrableOn_Icc
    measurableSet_Icc hbound
  simp only [Pi.add_apply, Pi.pow_apply] at hInt
  have hA : |scalarHamiltonianEndAction H v| ≤
      ∫ t in T, ((1 / 2 : ℝ) * |(star (v t) * d t).im| + |H (v t) - H 0|) := by
    calc
      _ ≤ |(1 / 2 : ℝ) * (∫ t in T, (star (v t) * d t).im)| +
          |∫ t in T, (H (v t) - H 0)| := abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (∫ t in T, |(star (v t) * d t).im|) +
          ∫ t in T, |H (v t) - H 0| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (abs_integral_le_integral_abs (f := fun t ↦ (star (v t) * d t).im))
          (by norm_num)) (abs_integral_le_integral_abs (f := fun t ↦ H (v t) - H 0))
      _ = _ := by
        rw [integral_add (harea.abs.integrableOn_Icc.const_mul _) hhamc.abs.integrableOn_Icc,
          integral_const_mul]
  have hC : 0 ≤ 1 / 4 + L ^ 2 / 2 + K := by positivity
  calc
    _ ≤ _ := hA.trans hInt
    _ = (1 / 2 : ℝ) * (∫ t in T, ‖R t‖ ^ 2) +
        (1 / 4 + L ^ 2 / 2 + K) * (∫ t in T, ‖v t‖ ^ 2) := by
      rw [integral_add (μ := volume.restrict T)
        (f := fun t ↦ (1 / 2 : ℝ) * ‖R t‖ ^ 2)
        (g := fun t ↦ (1 / 4 + L ^ 2 / 2 + K) * ‖v t‖ ^ 2)
        ((hRc.norm.pow 2).integrableOn_Icc.const_mul _)
        ((hv.continuousOn.norm.pow 2).integrableOn_Icc.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ (1 / 2 : ℝ) * (∫ t in T, ‖R t‖ ^ 2) +
        (1 / 4 + L ^ 2 / 2 + K) * (B * ∫ t in T, ‖R t‖ ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hvalue hC)
    _ = _ := by ring

/-- The two actual normal blocks satisfy the same value/action estimate,
with no smallness requirement because their force is identically zero. -/
theorem exists_scalarNormalEnd_actionEstimate :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ Native.StripAnalysis.scalarStripRealLine →
      v 1 ∈ Submodule.span ℝ {Complex.I} →
      ((∫ t in T, ‖v t‖ ^ 2) ≤ B * ∫ t in T,
        ‖scalarNonlinearEndResidual (fun _ ↦ 0) v t‖ ^ 2) ∧
      |scalarHamiltonianEndAction (fun _ ↦ 0) v| ≤
        C * ∫ t in T, ‖scalarNonlinearEndResidual (fun _ ↦ 0) v t‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := exists_scalarNormalEndWithin_spectralGap
  let B := 4 / γ ^ 2
  let C := (1 / 2 : ℝ) + (1 / 4 : ℝ) * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨B, hB, C, hC, fun v hv hl hu ↦ ?_⟩
  have hvalue : (∫ t in T, ‖v t‖ ^ 2) ≤ B * ∫ t in T,
      ‖scalarNonlinearEndResidual (fun _ ↦ 0) v t‖ ^ 2 := by
    apply nonlinearEnd_valueSq_integral_le (a := 0) hγ continuous_const hv
    · simpa only [scalarRealEndWithinOperator] using hgap v hv hl hu
    · intro t ht
      simp only [zero_smul, sub_self, norm_zero]
      positivity
  refine ⟨hvalue, ?_⟩
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, zero_mul] using
    (scalarHamiltonianEndAction_abs_le continuous_const continuous_const hv hB.le
      (L := 0) (K := 0) le_rfl le_rfl hvalue
      (fun t ht ↦ by simp) (fun t ht ↦ by simp))

end JainFirst.Pairwise

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open JainFirst.Simplification14

local notation "T" => Icc (0 : ℝ) 1
def scalarPairEquiv : ℂ ≃L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM

/-- The actual tangent force in complex coordinates centred at an endpoint angle. -/
def trineScalarEndForce (ε q : ℝ) (z : ℂ) : ℂ :=
  scalarPairEquiv.symm (balancedForce ε ((q, 0) + scalarPairEquiv z))

/-- The actual balanced Hamiltonian in the same centred coordinate. -/
def trineScalarEndHamiltonian (ε q : ℝ) (z : ℂ) : ℝ :=
  -ε * Real.cos (q + z.re) * Real.cos z.im

@[simp] theorem trineScalarEndForce_re (ε q : ℝ) (z : ℂ) :
    (trineScalarEndForce ε q z).re = -ε * Real.sin (q + z.re) * Real.cos z.im := by
  simp [trineScalarEndForce, scalarPairEquiv, balancedForce]

@[simp] theorem trineScalarEndForce_im (ε q : ℝ) (z : ℂ) :
    (trineScalarEndForce ε q z).im = -ε * Real.cos (q + z.re) * Real.sin z.im := by
  simp [trineScalarEndForce, scalarPairEquiv, balancedForce]

theorem contDiff_trineScalarEndForce (ε q : ℝ) :
    ContDiff ℝ ∞ (trineScalarEndForce ε q) := by
  have hb : ContDiff ℝ ∞ (balancedForce ε) := by
    unfold balancedForce
    exact (((contDiff_const.mul contDiff_fst.sin).mul contDiff_snd.cos).prodMk
      ((contDiff_const.mul contDiff_fst.cos).mul contDiff_snd.sin))
  exact scalarPairEquiv.symm.contDiff.comp
    (hb.comp (contDiff_const.add scalarPairEquiv.contDiff))

theorem contDiff_trineScalarEndHamiltonian (ε q : ℝ) :
    ContDiff ℝ ∞ (trineScalarEndHamiltonian ε q) := by
  have hq : ContDiff ℝ ∞ (fun z : ℂ ↦ q + z.re) :=
    contDiff_const.add Complex.reCLM.contDiff
  exact (contDiff_const.mul hq.cos).mul Complex.imCLM.contDiff.cos

@[simp] theorem trineScalarEndForce_zero {q : ℝ} (hq : Real.sin q = 0) (ε : ℝ) :
    trineScalarEndForce ε q 0 = 0 := by
  simp [trineScalarEndForce, scalarPairEquiv, balancedForce, hq]

theorem hasFDerivAt_trineScalarEndForce (ε q : ℝ) :
    HasFDerivAt (trineScalarEndForce ε q)
      ((-ε * Real.cos q) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hshift : HasFDerivAt (fun z : ℂ ↦ (q, 0) + scalarPairEquiv z)
      scalarPairEquiv.toContinuousLinearMap 0 :=
    scalarPairEquiv.toContinuousLinearMap.hasFDerivAt.const_add (q, 0)
  have hb := hasFDerivAt_balancedForce_real ε q
  have he : (q, (0 : ℝ)) + scalarPairEquiv 0 = (q, 0) := by simp
  rw [← he] at hb
  have h := scalarPairEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : ℂ)
    (hb.comp (0 : ℂ) hshift)
  convert h using 1
  · rfl
  · ext z
    simp

theorem hasFDerivAt_trineScalarEndHamiltonian_zero {q : ℝ} (hq : Real.sin q = 0) (ε : ℝ) :
    HasFDerivAt (trineScalarEndHamiltonian ε q) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
  have hr := Complex.reCLM.hasFDerivAt (x := (0 : ℂ))
  have hi := Complex.imCLM.hasFDerivAt (x := (0 : ℂ))
  have h := ((hr.const_add q).cos.const_mul (-ε)).mul hi.cos
  convert h using 1
  · funext z
    rfl
  · simp [hq]

/-- The zeroth-order Floer term is minus the Euclidean gradient of the
actual Hamiltonian, with the native sign convention. -/
theorem fderiv_trineScalarEndHamiltonian (ε q : ℝ) (z h : ℂ) :
    fderiv ℝ (trineScalarEndHamiltonian ε q) z h =
      -(star h * trineScalarEndForce ε q z).re := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have hd := ((hr.const_add q).cos.const_mul (-ε)).mul hi.cos
  change HasFDerivAt (trineScalarEndHamiltonian ε q) _ z at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    trineScalarEndForce_re, trineScalarEndForce_im, smul_eq_mul]
  ring

/-- A solution's scalar energy is exactly its area density plus the actual
Hamiltonian length derivative. -/
theorem trineScalarEnd_energy_identity (ε q : ℝ) (z ds dt : ℂ)
    (heq : ds + I * dt + trineScalarEndForce ε q z = 0) :
    ‖ds‖ ^ 2 = (star ds * dt).im +
      fderiv ℝ (trineScalarEndHamiltonian ε q) z ds := by
  rw [fderiv_trineScalarEndHamiltonian]
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.zero_re, Complex.zero_im] at hr hi
  simp only [Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im]
  have hr' := congrArg (fun x : ℝ ↦ ds.re * x) hr
  have hi' := congrArg (fun x : ℝ ↦ ds.im * x) hi
  simp only [mul_zero] at hr' hi'
  nlinarith [hr', hi']

/-- Smoothness and the genuine critical derivative give a quadratic bound on
the actual Hamiltonian, with no premise about a solution's asymptotics. -/
theorem exists_trineScalarEndHamiltonian_quadratic {q : ℝ} (hq : Real.sin q = 0) (ε : ℝ) :
    ∃ r > 0, ∃ K ≥ 0, ∀ z : ℂ, ‖z‖ ≤ r →
      |trineScalarEndHamiltonian ε q z - trineScalarEndHamiltonian ε q 0| ≤ K * ‖z‖ ^ 2 := by
  let H := trineScalarEndHamiltonian ε q
  have hH : ContDiff ℝ 2 (fun p : ℝ × ℂ ↦ H p.2) :=
    (contDiff_trineScalarEndHamiltonian ε q).of_le (by simp) |>.comp contDiff_snd
  obtain ⟨r, hr, K, hK⟩ :=
    (isCompact_singleton (x := (0 : ℝ))).exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
      (F := fun _ : ℝ ↦ H) (x := fun _ : ℝ ↦ (0 : ℂ))
      (fun p hp ↦ hH.contDiffAt) continuousOn_const
  refine ⟨r, hr, max K 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have h := hK 0 (mem_singleton _) z 0 hz (by simpa using hr.le)
  rw [(hasFDerivAt_trineScalarEndHamiltonian_zero hq ε).fderiv] at h
  have h' : |H z - H 0| ≤ K * ‖z‖ ^ 2 := by
    simpa only [zero_add, sub_zero, norm_zero, max_eq_left (norm_nonneg _),
      zero_apply, Real.norm_eq_abs, pow_two, mul_assoc] using h
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg ‖z‖))

/-- At an actual critical chord a small coordinate ball controls both the
nonlinear force error and the Hamiltonian correction. -/
theorem exists_trineScalarEnd_local_bounds {q : ℝ} (hq : Real.sin q = 0)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ r > 0, ∃ L ≥ 0, ∃ K ≥ 0, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖trineScalarEndForce ε q z - (-ε * Real.cos q) • z‖ ≤ (γ / 2) * ‖z‖ ∧
      ‖trineScalarEndForce ε q z‖ ≤ L * ‖z‖ ∧
      |trineScalarEndHamiltonian ε q z - trineScalarEndHamiltonian ε q 0| ≤ K * ‖z‖ ^ 2 := by
  let F := trineScalarEndForce ε q
  have hF : ContDiff ℝ 1 (fun p : ℝ × ℂ ↦ F p.2) :=
    (contDiff_trineScalarEndForce ε q).of_le (by simp) |>.comp contDiff_snd
  obtain ⟨r₁, hr₁, hrem⟩ :=
    (isCompact_singleton (x := (0 : ℝ))).exists_pos_forall_norm_sub_sub_fderiv_le
      (F := fun _ : ℝ ↦ F) (x := fun _ : ℝ ↦ (0 : ℂ))
      (fun p hp ↦ hF.contDiffAt) continuousOn_const (half_pos hγ)
  obtain ⟨r₂, hr₂, K, hK, hham⟩ := exists_trineScalarEndHamiltonian_quadratic hq ε
  let L := γ / 2 + |-ε * Real.cos q|
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, L, by dsimp [L]; positivity, K, hK,
    fun z hz ↦ ?_⟩
  have hn := hrem 0 (mem_singleton _) z (hz.trans (min_le_left _ _))
  change ‖trineScalarEndForce ε q (0 + z) - trineScalarEndForce ε q 0 -
    fderiv ℝ (trineScalarEndForce ε q) 0 z‖ ≤ (γ / 2) * ‖z‖ at hn
  rw [(hasFDerivAt_trineScalarEndForce ε q).fderiv] at hn
  simp only [zero_add, trineScalarEndForce_zero hq, sub_zero,
    smul_apply, ContinuousLinearMap.id_apply] at hn
  refine ⟨hn, ?_, hham z (hz.trans (min_le_right _ _))⟩
  calc
    ‖trineScalarEndForce ε q z‖ ≤
        ‖trineScalarEndForce ε q z - (-ε * Real.cos q) • z‖ + ‖(-ε * Real.cos q) • z‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (γ / 2) * ‖z‖ + |-ε * Real.cos q| * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hn le_rfl
    _ = L * ‖z‖ := by dsimp [L]; ring

/-- Every sufficiently small actual tangent slice has its values and corrected
action bounded by the squared nonlinear Floer residual. The constants are
chosen before the path; no weighted membership or decay is assumed. -/
theorem exists_trineScalarEnd_actionEstimate {ε : ℝ} (hε : 0 < ε)
    (hπ : 2 * ε ≤ Real.pi) (input : Bool) :
    ∃ r > 0, ∃ B > 0, ∃ C > 0, ∀ v : ℝ → ℂ, ContDiffOn ℝ 1 v T →
      v 0 ∈ Native.StripAnalysis.scalarStripRealLine →
      v 1 ∈ Native.StripAnalysis.scalarStripRealLine →
      (∀ t ∈ T, ‖v t‖ ≤ r) →
      ((∫ t in T, ‖v t‖ ^ 2) ≤ B * ∫ t in T,
        ‖scalarNonlinearEndResidual (trineScalarEndForce ε (trineConstantAngle input)) v t‖ ^ 2) ∧
      |scalarHamiltonianEndAction (trineScalarEndHamiltonian ε (trineConstantAngle input)) v| ≤
        C * ∫ t in T,
          ‖scalarNonlinearEndResidual (trineScalarEndForce ε (trineConstantAngle input)) v t‖ ^ 2 := by
  let q := trineConstantAngle input
  let a := trineConstantPotential ε input
  have hsinε : Real.sin ε ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hε (by linarith)).ne'
  have hsina : Real.sin a ≠ 0 := by
    cases input <;> simpa only [a, trineConstantPotential_eq, Bool.false_eq_true,
      ite_false, ite_true, Real.sin_neg, neg_ne_zero] using hsinε
  obtain ⟨γ, hγ, hgap⟩ := exists_scalarRealEndWithin_spectralGap a hsina
  obtain ⟨r, hr, L, hL, K, hK, hlocal⟩ :=
    exists_trineScalarEnd_local_bounds (sin_trineConstantAngle input) ε hγ
  let B := 4 / γ ^ 2
  let C := (1 / 2 : ℝ) + (1 / 4 + L ^ 2 / 2 + K) * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r, hr, B, hB, C, hC, fun v hv hl hu hsmall ↦ ?_⟩
  have hvalue : (∫ t in T, ‖v t‖ ^ 2) ≤ B * ∫ t in T,
      ‖scalarNonlinearEndResidual (trineScalarEndForce ε q) v t‖ ^ 2 := by
    apply nonlinearEnd_valueSq_integral_le hγ (contDiff_trineScalarEndForce ε q).continuous hv
    · simpa only [scalarRealEndWithinOperator] using hgap v hv hl hu
    · intro t ht
      exact (hlocal (v t) (hsmall t ht)).1
  refine ⟨hvalue, ?_⟩
  exact scalarHamiltonianEndAction_abs_le (contDiff_trineScalarEndForce ε q).continuous
    (contDiff_trineScalarEndHamiltonian ε q).continuous hv hB.le hL hK hvalue
    (fun t ht ↦ (hlocal (v t) (hsmall t ht)).2.1)
    (fun t ht ↦ (hlocal (v t) (hsmall t ht)).2.2)

end JainFirst.Pairwise.TrineAmbient
