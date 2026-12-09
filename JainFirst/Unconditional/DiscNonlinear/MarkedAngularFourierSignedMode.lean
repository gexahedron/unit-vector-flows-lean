module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed nonconstant-mode transport for a traced, reflected angular field.
Only angular right derivatives are required, so differentiability through the
reflection seam is not assumed. The zero radial end below is a proof cutoff,
not a physical boundary condition. No collar, weighted estimate, or gauge
identification is asserted. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)

private def markedAngularCoeffRead (k : ℤ) : C(Ang,ℂ) →L[ℝ] ℂ :=
  ((innerSL ℂ ((fourierBasis (T := τ)) k)).comp (ContinuousMap.toLp 2 Pθ ℂ)).restrictScalars ℝ

private theorem markedAngularCoeffRead_eq (k : ℤ) (z : C(Ang,ℂ)) :
    markedAngularCoeffRead k z = fourierCoeff z k := by
  let Z := ContinuousMap.toLp 2 Pθ ℂ z
  change inner ℂ ((fourierBasis (T := τ)) k) Z = _
  rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  exact fourierCoeff_toLp z k

private theorem markedAngular_liftCoeff (f : Ang → ℂ) (k : ℤ) :
    fourierCoeffOn (show 0 < τ by positivity) (fun u : ℝ => f (u : Ang)) k = fourierCoeff f k := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral f k 0]
  simp

/-- On one whole period the seam takes its actual right derivative; the
two endpoint values coincide because the function is on the same circle. -/
private theorem markedAngular_rightDerivativeCoeff (z : C(Ang,ℂ)) (v : Ang → ℂ)
    {k : ℤ} (hk : k ≠ 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) τ, HasDerivWithinAt (fun u:ℝ => z (u:Ang)) (v (t:Ang)) (Ioi t) t)
    (hi : IntervalIntegrable (fun t:ℝ => v (t:Ang)) volume 0 τ) :
    fourierCoeff v k = Complex.I * (k:ℂ) * fourierCoeff z k := by
  have hp : (0:ℝ) < τ := by positivity
  have hper : z ((τ:ℝ):Ang) = z ((0:ℝ):Ang) := by
    exact congrArg z (by simp)
  have hraw := fourierCoeffOn_of_hasDeriv_right (f := fun u:ℝ => z (u:Ang)) hp hk
    (z.continuous.comp (AddCircle.continuous_mk' τ)).continuousOn
    (fun t ht => hd t (by simpa only [min_eq_left hp.le,max_eq_right hp.le] using ht)) hi
  rw [hper,sub_self,mul_zero,zero_sub,markedAngular_liftCoeff,markedAngular_liftCoeff] at hraw
  let B : ℂ := -2 * (Real.pi:ℂ) * Complex.I * (k:ℂ)
  have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hki : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hb : B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hki
  have ht : (2 * (Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have eqn : fourierCoeff (z:Ang→ℂ) k = (1/B) * -(2 * (Real.pi:ℂ) * fourierCoeff v k) := by
    simpa [B] using hraw
  have he : B * fourierCoeff z k = -(2 * (Real.pi:ℂ) * fourierCoeff v k) := by
    calc
      _ = B * ((1/B) * -(2 * (Real.pi:ℂ) * fourierCoeff v k)) :=
        congrArg (fun u:ℂ => B*u) eqn
      _ = _ := by rw [one_div,←mul_assoc,mul_inv_cancel₀ hb,one_mul]
  apply mul_left_cancel₀ ht
  dsimp only [B] at he
  linear_combination he

/-- The actual scalar forcing after applying the proof cutoff to a reflected
field: χ(h_x+i h_θ)+χ' h. Its Fourier coefficient below is taken with
angular probability Haar, not the unnormalised Lebesgue integral. -/
def markedAngularCutForcing (χ dχ : ℝ → ℝ) (h hx : ℝ → C(Ang,ℂ)) (hθ : ℝ → Ang → ℂ)
    (t:ℝ) : Ang → ℂ :=
  (χ t:ℂ) • ((hx t : Ang → ℂ) + Complex.I • hθ t) + (dχ t:ℂ) • (h t : Ang → ℂ)

/-- On the sign-selected compact radial interval use the future end for
positive k and past end for negative k. χ=0 there; the original field h
is unrestricted there. Its x-derivative is a derivative in angular sup
norm, while the θ-derivative need only exist from the right within one
period (the two reflected smooth sectors may have unequal angular jets). -/
theorem markedAngular_cutoff_signedMode (h hx : ℝ → C(Ang,ℂ)) (hθ : ℝ → Ang → ℂ)
    (χ dχ : ℝ → ℝ) {k : ℤ} {x e : ℝ}
    (hside : 0 < k ∧ x ≤ e ∨ k < 0 ∧ e ≤ x)
    (hχx : χ x = 1) (hχe : χ e = 0)
    (hr : ∀ t ∈ uIcc x e, HasDerivAt h (hx t) t)
    (hr' : ContinuousOn hx (uIcc x e))
    (hc : ∀ t ∈ uIcc x e, HasDerivAt χ (dχ t) t)
    (hc' : ContinuousOn dχ (uIcc x e))
    (hd : ∀ t ∈ uIcc x e, ∀ θ ∈ Ioo (0:ℝ) τ,
      HasDerivWithinAt (fun u:ℝ => h t (u:Ang)) (hθ t (θ:Ang)) (Ioi θ) θ)
    (hi : ∀ t ∈ uIcc x e, IntervalIntegrable (fun θ:ℝ => hθ t (θ:Ang)) volume 0 τ)
    (hi' : ∀ t ∈ uIcc x e, Integrable (hθ t) Pθ) :
    let G := fun t => fourierCoeff (markedAngularCutForcing χ dχ h hx hθ t) k
    let W := fun t => (Real.exp ((k:ℝ) * (x-t)):ℂ)
    fourierCoeff (h x) k = if 0 < k then -(∫ t in x..e, W t * G t)
      else ∫ t in e..x, W t * G t := by
  let A := fun t => markedAngularCoeffRead k (h t)
  let B := fun t => markedAngularCoeffRead k (hx t)
  let G := fun t => fourierCoeff (markedAngularCutForcing χ dχ h hx hθ t) k
  let K := fun t => (Real.exp ((k:ℝ) * (x-t)):ℂ)
  have hk : k ≠ 0 := hside.elim (fun p => p.1.ne') (fun p => p.1.ne)
  have ha (t) (ht : t ∈ uIcc x e) : HasDerivAt A (B t) t :=
    (markedAngularCoeffRead k).hasFDerivAt.comp_hasDerivAt t (hr t ht)
  have hK (t:ℝ) : HasDerivAt K (-(k:ℂ) * K t) t := by
    have d : HasDerivAt (fun y:ℝ => (k:ℝ)*(x-y)) (-(k:ℝ)) t := by
      simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul (k:ℝ)
    simpa [K,mul_comm] using ((Real.hasDerivAt_exp _).comp t d).ofReal_comp
  have hG (t) (ht : t ∈ uIcc x e) :
      G t = (χ t:ℂ) * (B t - (k:ℂ)*A t) + (dχ t:ℂ)*A t := by
    have ih : Integrable (h t : Ang → ℂ) Pθ :=
      (h t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ix : Integrable (hx t : Ang → ℂ) Pθ :=
      (hx t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ic := (ix.add ((hi' t ht).smul Complex.I)).smul (χ t:ℂ)
    have ig := ih.smul (dχ t:ℂ)
    dsimp only [G,markedAngularCutForcing,B,A]
    rw [fourierCoeff.add ic ig,Pi.add_apply,fourierCoeff.const_smul,fourierCoeff.const_smul,
      fourierCoeff.add ix ((hi' t ht).smul Complex.I),Pi.add_apply,fourierCoeff.const_smul,
      markedAngular_rightDerivativeCoeff (h t) (hθ t) hk (hd t ht) (hi t ht)]
    simp only [smul_eq_mul,markedAngularCoeffRead_eq]
    linear_combination ((χ t:ℂ) * (k:ℂ) * fourierCoeff (h t) k) * Complex.I_sq
  have hcx : ContinuousOn (fun t => (χ t:ℂ)) (uIcc x e) := fun t ht =>
    (hc t ht).ofReal_comp.continuousAt.continuousWithinAt
  have hdc : ContinuousOn (fun t => (dχ t:ℂ)) (uIcc x e) :=
    Complex.continuous_ofReal.comp_continuousOn hc'
  have hac : ContinuousOn A (uIcc x e) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have hbc : ContinuousOn B (uIcc x e) := (markedAngularCoeffRead k).continuous.comp_continuousOn hr'
  have hgc : ContinuousOn G (uIcc x e) :=
    ((hcx.mul (hbc.sub (continuousOn_const.mul hac))).add (hdc.mul hac)).congr hG
  have hkc : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have dprod (t) (ht : t ∈ uIcc x e) :
      HasDerivAt (fun y => K y * ((χ y:ℂ)*A y)) (K t * G t) t := by
    convert (hK t).mul ((hc t ht).ofReal_comp.mul (ha t ht)) using 1
    rw [hG t ht]
    simp only [Pi.mul_apply]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt dprod
    (hkc.continuousOn.mul hgc).intervalIntegrable
  have H' : (∫ t in x..e, K t * G t) = -fourierCoeff (h x) k := by
    simpa [hχe,hχx,K,A,markedAngularCoeffRead_eq] using H
  change fourierCoeff (h x) k = if 0 < k then -(∫ t in x..e, K t * G t)
    else ∫ t in e..x, K t * G t
  split_ifs
  · rw [H',neg_neg]
  · rw [intervalIntegral.integral_symm,H',neg_neg]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_cutoff_signedMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_cutoff_signedMode
