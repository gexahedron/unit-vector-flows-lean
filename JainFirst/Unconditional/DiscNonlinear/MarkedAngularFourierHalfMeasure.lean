module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedLogAnnulusDensity
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! No radial invariance of the actual density is needed. The input reads a
true angular scalar and its conjugate on both open sectors, allowing the two
physical forcing jets to take different one-sided values at the seam. -/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped Interval ComplexConjugate

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)

/-- The literal original half-angle fourth moment; no averaging in D. -/
def markedAngularHalfDensityMoment (upper : Bool) (R x : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, markedLogAnnulusDensity upper 0 R (x/R+1/2,θ) * ‖u θ‖^4

/-- Fourth-power transition from the actual reflected circle field to its
physical half. Neither angular endpoint value of the forcing enters. -/
theorem markedAngular_reflected_fourth_mass (F : Ang → ℂ) (u : ℝ → ℂ)
    (hl : ∀ θ ∈ Ioo (0:ℝ) Real.pi, F (θ:Ang) = u θ)
    (hr : ∀ θ ∈ Ioo Real.pi τ, F (θ:Ang) = conj (u (τ-θ)))
    (hi : IntervalIntegrable (fun θ:ℝ => ‖F (θ:Ang)‖^4) volume 0 Real.pi)
    (hj : IntervalIntegrable (fun θ:ℝ => ‖F (θ:Ang)‖^4) volume Real.pi τ) :
    (∫ θ : Ang, ‖F θ‖^4 ∂Pθ) = Real.pi⁻¹*(∫ θ in (0:ℝ)..Real.pi, ‖u θ‖^4) := by
  let f := fun θ:ℝ => ‖u θ‖^4
  let z := fun θ:ℝ => ‖F (θ:Ang)‖^4
  have p := Real.pi_pos
  have hp : Real.pi ≤ τ := by linarith
  have h₁ : (∫ θ in (0:ℝ)..Real.pi,z θ) = ∫ θ in (0:ℝ)..Real.pi,f θ :=
    intervalIntegral.integral_congr_Ioo_of_le p.le (fun θ hθ => by simp [z,f,hl θ hθ])
  have h₂ : (∫ θ in Real.pi..τ, z θ) = ∫ θ in Real.pi..τ, f (τ-θ) :=
    intervalIntegral.integral_congr_Ioo_of_le hp (fun θ hθ => by simp [z,f,hr θ hθ])
  have hg : (∫ θ in Real.pi..τ, f (τ-θ)) = ∫ θ in (0:ℝ)..Real.pi, f θ := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self]
    congr 1; ring
  have H := AddCircle.intervalIntegral_preimage τ 0 (fun θ : Ang => ‖F θ‖^4)
  simp only [zero_add] at H
  rw [AddCircle.integral_haarAddCircle,←H]
  change τ⁻¹*(∫ θ in (0:ℝ)..τ,z θ) = Real.pi⁻¹*(∫ θ in (0:ℝ)..Real.pi,f θ)
  rw [←intervalIntegral.integral_add_adjacent_intervals hi hj,h₁,h₂,hg]
  field_simp [Real.pi_ne_zero]
  ring

/-- Actual lower comparison at the fourth-power level. The left contains
the exact Haar moment, the right uses the measured density before doing
the angular integral. No equality of D at different angles is needed. -/
theorem markedAngular_reflected_measured_fourth (upper:Bool) {R x:ℝ}
    (hR:0<R) (hhead:Real.exp (-R)<1/8) (hx:x ∈ Icc (-R/2) (R/2))
    (F : Ang → ℂ) (u : ℝ → ℂ)
    (hl : ∀ θ ∈ Ioo (0:ℝ) Real.pi, F (θ:Ang) = u θ)
    (hr : ∀ θ ∈ Ioo Real.pi τ, F (θ:Ang) = conj (u (τ-θ)))
    (hi : IntervalIntegrable (fun θ:ℝ => ‖F (θ:Ang)‖^4) volume 0 Real.pi)
    (hj : IntervalIntegrable (fun θ:ℝ => ‖F (θ:Ang)‖^4) volume Real.pi τ)
    (hu : IntervalIntegrable (fun θ => ‖u θ‖^4) volume 0 Real.pi)
    (hD : IntervalIntegrable (fun θ => markedLogAnnulusDensity upper 0 R (x/R+1/2,θ)*‖u θ‖^4)
      volume 0 Real.pi) :
    (Real.exp (-3*R))⁻¹*Real.exp (-2*|x|)*(∫ θ : Ang, ‖F θ‖^4 ∂Pθ) ≤
      (9/Real.pi)*markedAngularHalfDensityMoment upper R x u := by
  let b := (Real.exp (-3*R))⁻¹*Real.exp (-2*|x|)/9
  have hq : x/R+1/2 ∈ Icc (0:ℝ) 1 := by
    constructor
    · have h := (le_div_iff₀ hR).mpr (show (-1/2:ℝ)*R ≤ x by linarith [hx.1]); linarith
    · have h := (div_le_iff₀ hR).mpr (show x ≤ (1/2:ℝ)*R by linarith [hx.2]); linarith
  have hc : R * ((x/R+1/2)-1/2) = x := by field_simp [hR.ne']; ring
  have hz (θ:ℝ) (hθ:θ ∈ Icc (0:ℝ) Real.pi) :
      b ≤ markedLogAnnulusDensity upper 0 R (x/R+1/2,θ) := by
    have H := (markedLogAnnulusDensity_eq_and_bounds upper 0 hR hhead
      (q:=(x/R+1/2,θ)) ⟨hq,hθ⟩).2.1
    simpa only [hc, b] using H
  have H := intervalIntegral.integral_mono_on Real.pi_pos.le (hu.const_mul b) hD
    (fun θ hθ => mul_le_mul_of_nonneg_right (hz θ hθ) (by positivity : 0 ≤ ‖u θ‖^4))
  rw [intervalIntegral.integral_const_mul] at H
  rw [markedAngular_reflected_fourth_mass F u hl hr hi hj]
  change _ ≤ (9/Real.pi)*(∫ θ in (0:ℝ)..Real.pi, markedLogAnnulusDensity upper 0 R
    (x/R+1/2,θ)*‖u θ‖^4)
  calc
    _ = (9/Real.pi)*(b*(∫ θ in (0:ℝ)..Real.pi, ‖u θ‖^4)) := by dsimp [b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

/-- Quarter-root form adapted to the weighted Fourier packet multiplier:
the compensation is exp(|x|/2) and the original normalization
(9/π)^{1/4}; no angular-averaged stand-in for the density. -/
theorem markedAngular_reflected_measured_quarter (upper:Bool) {R x:ℝ}
    (hR:0<R) (hhead:Real.exp (-R)<1/8) (hx:x ∈ Icc (-R/2) (R/2))
    (F : Ang → ℂ) (u : ℝ → ℂ)
    (hl : ∀ θ ∈ Ioo (0:ℝ) Real.pi, F (θ:Ang) = u θ)
    (hr : ∀ θ ∈ Ioo Real.pi τ, F (θ:Ang) = conj (u (τ-θ)))
    (hi : IntervalIntegrable (fun θ:ℝ => ‖F (θ:Ang)‖^4) volume 0 Real.pi)
    (hj : IntervalIntegrable (fun θ:ℝ => ‖F (θ:Ang)‖^4) volume Real.pi τ)
    (hu : IntervalIntegrable (fun θ => ‖u θ‖^4) volume 0 Real.pi)
    (hD : IntervalIntegrable (fun θ => markedLogAnnulusDensity upper 0 R (x/R+1/2,θ)*‖u θ‖^4)
      volume 0 Real.pi) (hmem:MemLp F 4 Pθ) :
    Real.exp (3*R/4) * lpNorm F 4 Pθ ≤
    Real.exp (|x|/2)*(9/Real.pi)^(1/4:ℝ)*markedAngularHalfDensityMoment upper R x u^(1/4:ℝ) := by
  let M := ∫ θ : Ang, ‖F θ‖^4 ∂Pθ
  have hm : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  have he : (Real.exp (-3*R))⁻¹*Real.exp (-2*|x|) = Real.exp (3*R-2*|x|) := by
    rw [←Real.exp_neg,←Real.exp_add]; congr 1; ring
  have H := markedAngular_reflected_measured_fourth upper hR hhead hx F u hl hr hi hj hu hD
  rw [he] at H
  have hd : 0 ≤ markedAngularHalfDensityMoment upper R x u := by
    have H' : (0:ℝ) ≤ (9/Real.pi)*markedAngularHalfDensityMoment upper R x u :=
      (mul_nonneg (Real.exp_pos _).le hm).trans H
    exact nonneg_of_mul_nonneg_right H' (by positivity : 0<9/Real.pi)
  have hroot := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le hm) H (by norm_num : (0:ℝ)≤1/4)
  rw [Real.mul_rpow (Real.exp_pos _).le hm,←Real.exp_mul,
    Real.mul_rpow (by positivity : (0:ℝ)≤9/Real.pi) hd] at hroot
  have hF : lpNorm F 4 Pθ = M^(1/4:ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hmem.aestronglyMeasurable]
    norm_num [M,one_div]
  rw [hF]
  calc
    _ = Real.exp (|x|/2)*(Real.exp ((3*R-2*|x|)*(1/4))*(M^(1/4:ℝ))) := by
      rw [←mul_assoc,←Real.exp_add]; congr 2; ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_fourth_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_fourth_mass

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_measured_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_measured_fourth

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_measured_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_measured_quarter
