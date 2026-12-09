module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierSignedMode
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierFinitePackets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierRadialKernel
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sign-specific finite mode sum for the actual cutoff of the scalar
reflected field. The derivative of the angular variable may jump at the
reflecting seams. No coefficient ODE and no finite packet estimate enter
as hypotheses. The geometric old-frame reflection and the W endpoint
readout are deliberately not asserted by this analytical lemma. -/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped Interval Topology BigOperators ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)
local notation "J" => markedAngularWeightedRadialKernel

/-- Integers +1,+2,… or −1,−2,… in one half-packet. -/
def markedAngularHalfFreq (future : Bool) : ℕ ↪ ℤ :=
  if future then ⟨fun n => (n:ℤ)+1, by
    intro a b hab
    change (a:ℤ)+1 = (b:ℤ)+1 at hab
    omega⟩
  else ⟨fun n => -((n:ℤ)+1), by
    intro a b hab
    change -((a:ℤ)+1) = -((b:ℤ)+1) at hab
    omega⟩

/-- Corresponding future/past positive radial difference. -/
def markedAngularHalfTime (future : Bool) (x : ℝ) : ℝ := if future then x else -x

private theorem angularL2_le_four (u : Ang → ℂ) (hu : MemLp u 4 Pθ) :
    Real.sqrt (∫ θ, ‖u θ‖^2 ∂Pθ) ≤ lpNorm u 4 Pθ := by
  have he : Real.sqrt (∫ θ, ‖u θ‖^2 ∂Pθ) = lpNorm u 2 Pθ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num
  rw [he, ←toReal_eLpNorm, ←toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (f:=u) (μ:=Pθ) (by norm_num : (2:ℝ≥0∞) ≤ 4))

private theorem scalarSlicePacket (u : Ang → ℂ) (hu : MemLp u 4 Pθ) (e : ℕ ↪ ℤ)
    (F : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    Real.exp (s/2) * (∑ n ∈ F, Real.exp (-s)^(n+1)*‖fourierCoeff u (e n)‖) ≤
      J s * lpNorm u 4 Pθ := by
  let r := Real.exp (-s)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr₂ : r^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0<1+r by linarith)]
  let d := r^2*(1-r^2)⁻¹
  have hd : 0 ≤ d := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by linarith))
  have hL₂ := hu.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  let v := hL₂.toLp u
  have ha : (v : Ang → ℂ) =ᵐ[Pθ] u := hL₂.coeFn_toLp
  have hA := markedAngular_finite_oneSided_packet v e F hr₀ hr
  rw [fourierCoeff_congr_ae ha] at hA
  have hB : (∫ θ, ‖v θ‖^2 ∂Pθ) = ∫ θ, ‖u θ‖^2 ∂Pθ :=
    integral_congr_ae (ha.mono fun _ h => congrArg (fun w : ℂ => ‖w‖^2) h)
  rw [hB] at hA
  let z := ∑ n ∈ F, r^(n+1)*‖fourierCoeff u (e n)‖
  have hz : 0 ≤ z := Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hr₀ _) (norm_nonneg _)
  have hsq : z^2 ≤ d*(∫ θ, ‖u θ‖^2 ∂Pθ) := hA
  have hz' := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hz,Real.sqrt_mul hd] at hz'
  have hp := markedAngularWeightedRadialKernel_eq_packet hs
  change Real.exp (s/2) * Real.sqrt d = J s at hp
  change Real.exp (s/2) * z ≤ _
  calc
    _ ≤ Real.exp (s/2) * (Real.sqrt d * lpNorm u 4 Pθ) :=
      mul_le_mul_of_nonneg_left (hz'.trans (mul_le_mul_of_nonneg_left
        (angularL2_le_four u hu) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    _ = _ := by rw [←mul_assoc,hp]

/-- At the actual radial slice the two product-rule terms are controlled
separately. Thus the tail exponent is needed only for χ' times h. -/
theorem markedAngular_productRule_packet
    (h hx : ℝ → C(Ang,ℂ)) (hθ : ℝ → Ang → ℂ) (χ dχ : ℝ → ℝ)
    (e : ℕ ↪ ℤ) (F : Finset ℕ) (t : ℝ) {s : ℝ} (hs : 0 < s)
    (hH : MemLp ((hx t : Ang → ℂ) + Complex.I • hθ t) 4 Pθ) :
    Real.exp (s/2) * (∑ n ∈ F, Real.exp (-s)^(n+1) *
      ‖fourierCoeff (markedAngularCutForcing χ dχ h hx hθ t) (e n)‖) ≤
    J s * (|χ t| * lpNorm ((hx t : Ang → ℂ) + Complex.I • hθ t) 4 Pθ +
      |dχ t| * lpNorm (h t : Ang → ℂ) 4 Pθ) := by
  let H : Ang → ℂ := (hx t : Ang → ℂ) + Complex.I • hθ t
  have hz : MemLp (h t : Ang → ℂ) 4 Pθ := (h t).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ih : Integrable H Pθ := hH.integrable (by norm_num)
  have iz : Integrable (h t : Ang → ℂ) Pθ := hz.integrable (by norm_num)
  let r := Real.exp (-s)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  let Z := markedAngularCutForcing χ dχ h hx hθ t
  have hk (k:ℤ) : ‖fourierCoeff Z k‖ ≤ |χ t| * ‖fourierCoeff H k‖+
      |dχ t| * ‖fourierCoeff (h t) k‖ := by
    change ‖fourierCoeff ((χ t:ℂ) • H + (dχ t:ℂ) • (h t : Ang → ℂ)) k‖ ≤ _
    rw [fourierCoeff.add (ih.smul _) (iz.smul _), Pi.add_apply,
      fourierCoeff.const_smul, fourierCoeff.const_smul]
    simpa [norm_smul,Real.norm_eq_abs] using norm_add_le
      ((χ t:ℂ) • fourierCoeff H k) ((dχ t:ℂ) • fourierCoeff (h t) k)
  let N (u:Ang→ℂ) := ∑ n ∈ F, r^(n+1)*‖fourierCoeff u (e n)‖
  have hsum : N Z ≤ |χ t| * N H+ |dχ t| * N (h t) := by
    dsimp only [N]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    calc
      _ ≤ r^(n+1)*(|χ t| * ‖fourierCoeff H (e n)‖+ |dχ t| * ‖fourierCoeff (h t) (e n)‖) :=
        mul_le_mul_of_nonneg_left (hk _) (pow_nonneg hr _)
      _ = _ := by ring
  change Real.exp (s/2)*N Z ≤ J s*(|χ t| * lpNorm H 4 Pθ+ |dχ t| * lpNorm (h t : Ang → ℂ) 4 Pθ)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = |χ t| * (Real.exp (s/2)*N H)+ |dχ t| * (Real.exp (s/2)*N (h t)) := by ring
    _ ≤ |χ t| * (J s*lpNorm H 4 Pθ)+ |dχ t| * (J s*lpNorm (h t : Ang → ℂ) 4 Pθ) :=
      add_le_add (mul_le_mul_of_nonneg_left (scalarSlicePacket H hH e F hs) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (scalarSlicePacket (h t) hz e F hs) (abs_nonneg _))
    _ = _ := by ring

/-- Smooth-core analytic input on the original radius interval. The L²
representative of H is required to represent its literal expression,
not to obey any differential equation. Continuity in radial L² is supplied
by the two smooth closed half-rectangles, not by angular C¹ at the seam.
The endpoint and reflection conditions belong to the separate physical
half-sector consumer; this directional identity is valid without them. -/
structure MarkedAngularRadialCore (L : ℝ) where
  h : ℝ → C(Ang,ℂ)
  hx : ℝ → C(Ang,ℂ)
  hθ : ℝ → Ang → ℂ
  χ : ℝ → ℝ
  dχ : ℝ → ℝ
  χ0 : χ 0 = 1
  χneg : χ (-L) = 0
  χpos : χ L = 0
  hr : ∀ t ∈ Icc (-L) L, HasDerivAt h (hx t) t
  hr' : ContinuousOn hx (Icc (-L) L)
  hc : ∀ t ∈ Icc (-L) L, HasDerivAt χ (dχ t) t
  hc' : ContinuousOn dχ (Icc (-L) L)
  hd : ∀ t ∈ Icc (-L) L, ∀ θ ∈ Ioo (0:ℝ) τ,
    HasDerivWithinAt (fun u:ℝ => h t (u:Ang)) (hθ t (θ:Ang)) (Ioi θ) θ
  hi : ∀ t ∈ Icc (-L) L, IntervalIntegrable (fun θ:ℝ => hθ t (θ:Ang)) volume 0 τ
  hi' : ∀ t ∈ Icc (-L) L, Integrable (hθ t) Pθ
  H₂ : ℝ → Lp ℂ 2 Pθ
  H₂cont : ContinuousOn H₂ (Icc (-L) L)
  H₂ae : ∀ t ∈ Icc (-L) L,
    (H₂ t : Ang → ℂ) =ᵐ[Pθ] ((hx t : Ang → ℂ) + Complex.I • hθ t)

private theorem analyticCore_coeffCont {L:ℝ} (U : MarkedAngularRadialCore L) (k:ℤ) :
    ContinuousOn (fun t => fourierCoeff (markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ t) k)
      (Icc (-L) L) := by
  let A : Lp ℂ 2 Pθ →L[ℂ] ℂ := innerSL ℂ ((fourierBasis (T:=τ)) k)
  have ha (v : Lp ℂ 2 Pθ) : A v = fourierCoeff v k := by
    change inner ℂ ((fourierBasis (T:=τ)) k) v = _
    rw [←HilbertBasis.repr_apply_apply, fourierBasis_repr]
  let B := (A.comp (ContinuousMap.toLp 2 Pθ ℂ))
  have hb (v : C(Ang,ℂ)) : B v = fourierCoeff v k :=
    (ha _).trans (fourierCoeff_toLp v k)
  have hc : ContinuousOn (fun t => (U.χ t : ℂ)) (Icc (-L) L) :=
    fun t ht => (U.hc t ht).ofReal_comp.continuousAt.continuousWithinAt
  have hd := Complex.continuous_ofReal.comp_continuousOn U.hc'
  have hcont : ContinuousOn U.h (Icc (-L) L) := fun t ht =>
    (U.hr t ht).continuousAt.continuousWithinAt
  apply ((hc.mul (A.continuous.comp_continuousOn U.H₂cont)).add
    (hd.mul (B.continuous.comp_continuousOn hcont))).congr
  intro t ht
  have ix : Integrable (U.hx t : Ang → ℂ) Pθ :=
    (U.hx t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ih : Integrable (U.h t : Ang → ℂ) Pθ :=
    (U.h t).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv := (ix.add ((U.hi' t ht).smul Complex.I)).smul (U.χ t:ℂ)
  change fourierCoeff (markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ t) k =
    (U.χ t : ℂ) * A (U.H₂ t) + (U.dχ t : ℂ) * B (U.h t)
  simp only [markedAngularCutForcing, fourierCoeff.add hv (ih.smul _), Pi.add_apply,
    fourierCoeff.const_smul, smul_eq_mul, ha, hb,
    congrFun (fourierCoeff_congr_ae (U.H₂ae t ht)) k]

/-- Actual compactly integrated coefficient bound, future for positive
frequencies/past for negative. The finite sum is unrestricted, the
angular jet uses its right derivative and h itself is unrestricted at
both radial exits. -/
theorem markedAngular_radial_finite_transfer {L:ℝ} (hL:0≤L) (U : MarkedAngularRadialCore L)
    (future:Bool) (F:Finset ℕ) :
    (∑ n ∈ F, ‖fourierCoeff (U.h 0) (markedAngularHalfFreq future n)‖) ≤
      ∫ s in (0:ℝ)..L, ∑ n ∈ F, Real.exp (-s)^(n+1) *
        ‖fourierCoeff (markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ (markedAngularHalfTime future s))
          (markedAngularHalfFreq future n)‖ := by
  classical
  let Z := markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ
  let E := markedAngularHalfTime future L
  let e := markedAngularHalfFreq future
  let ω := markedAngularHalfTime future
  have hsub : uIcc (0:ℝ) E ⊆ Icc (-L) L := by
    cases future
    · change uIcc (0:ℝ) (-L) ⊆ Icc (-L) L
      rw [uIcc_of_ge (by linarith)]
      exact Icc_subset_Icc le_rfl hL
    · change uIcc (0:ℝ) L ⊆ Icc (-L) L
      rw [uIcc_of_le hL]
      exact Icc_subset_Icc (by linarith) le_rfl
  have hmap : MapsTo ω (Icc (0:ℝ) L) (Icc (-L) L) := by
    intro t ht
    cases future
    · change -L ≤ -t ∧ -t ≤ L
      constructor <;> linarith [ht.1,ht.2]
    · change -L ≤ t ∧ t ≤ L
      exact ⟨by linarith [ht.1],ht.2⟩
  have hω : Continuous ω := by
    cases future
    · exact (continuous_neg : Continuous (fun t:ℝ => -t))
    · exact (continuous_id : Continuous (fun t:ℝ => t))
  have hχE : U.χ E=0 := by cases future <;> first | exact U.χneg | exact U.χpos
  have hpos (n:ℕ) : 0<e n ∧ 0≤E ∨ e n<0 ∧ E≤0 := by
    cases future
    · right; exact ⟨by change -((n:ℤ)+1)<0; omega, by change -L≤0; linarith⟩
    · left; exact ⟨by change 0<(n:ℤ)+1; omega, hL⟩
  have negconv (f:ℝ→ℂ) : (∫ x in -L..0, f x) = ∫ s in 0..L, f (-s) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a:=0) (b:=L) f).symm
  have h1 (n:ℕ) : ‖fourierCoeff (U.h 0) (e n)‖ ≤
      ∫ s in (0:ℝ)..L, Real.exp (-s)^(n+1)*‖fourierCoeff (Z (ω s)) (e n)‖ := by
    have H := markedAngular_cutoff_signedMode U.h U.hx U.hθ U.χ U.dχ (k:=e n) (x:=0)
      (e:=E) (hpos n) U.χ0 hχE (fun t ht => U.hr t (hsub ht)) (U.hr'.mono hsub)
      (fun t ht => U.hc t (hsub ht)) (U.hc'.mono hsub) (fun t ht => U.hd t (hsub ht))
      (fun t ht => U.hi t (hsub ht)) (fun t ht => U.hi' t (hsub ht))
    cases future
    · have h := H
      simp [e,E,ω,markedAngularHalfFreq,markedAngularHalfTime] at h ⊢
      rw [h,negconv]
      apply (intervalIntegral.norm_integral_le_integral_norm hL).trans_eq
      apply intervalIntegral.integral_congr
      intro t _
      simp [Z,←Real.exp_nat_mul]
      ring_nf
      left
      rw [Complex.norm_exp]
      congr 1
      simp
    · have h := H
      simp [e,E,ω,markedAngularHalfFreq,markedAngularHalfTime] at h ⊢
      rw [h,norm_neg]
      apply (intervalIntegral.norm_integral_le_integral_norm hL).trans_eq
      apply intervalIntegral.integral_congr
      intro t _
      simp [Z,←Real.exp_nat_mul]
      ring_nf
      left
      rw [Complex.norm_exp]
      congr 1
      simp
  let f (n:ℕ) (s:ℝ) := Real.exp (-s)^(n+1)*‖fourierCoeff (Z (ω s)) (e n)‖
  have hf (n:ℕ) : IntervalIntegrable (f n) volume 0 L := by
    have cc := (analyticCore_coeffCont U (e n)).comp hω.continuousOn hmap
    have c : ContinuousOn (f n) (Icc (0:ℝ) L) :=
      ((Real.continuous_exp.comp continuous_neg).pow _).continuousOn.mul cc.norm
    exact (by simpa only [uIcc_of_le hL] using c : ContinuousOn (f n) (uIcc 0 L)).intervalIntegrable
  exact (Finset.sum_le_sum (fun n _ => h1 n)).trans_eq (intervalIntegral.integral_finsetSum (fun n _ => hf n)).symm

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_productRule_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_productRule_packet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_radial_finite_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_radial_finite_transfer
