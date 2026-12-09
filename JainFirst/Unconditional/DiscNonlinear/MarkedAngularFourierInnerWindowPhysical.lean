module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierPhysicalSample
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierWindowNumerator
public import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restricted two-ended convolution on the original reflected physical rows.
The signed Fourier numerator is integrated in the actual half-sector
marginal, with the original cutoff and slice mean. The physical core
and its reflected traces are inputs; no matched gauge theorem is claimed. -/

@[expose] public noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Interval Topology
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
local notation "Ang" => AddCircle (2*Real.pi : ℝ)
local notation "J" => markedAngularWeightedRadialKernel
local notation "c∞" => (Real.sqrt (1-Real.exp (-2)))⁻¹

/-- Two signs, with the original singular kernel evaluated only at positive
distances; J(0)=0 by its actual totalized definition. -/
def markedWindowKernel (b z:ℝ) : ℝ≥0∞ :=
  if b≤|z| then ENNReal.ofReal (J |z|) else 0
def markedWindowCost (b:ℝ) : ℝ≥0∞ := ∫⁻ s:ℝ,markedWindowKernel b s
def markedWindowEdgeBands (L:ℝ) : Set ℝ := Icc (-L) L ∩ {t | L-1≤|t|}
def markedWindowRow {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ} (A:MarkedAngularPhysicalHalf upper R F)
    (t:ℝ) : ℝ≥0∞ := ENNReal.ofReal (markedAngularHalfDensityMoment upper R t (A.u t)^(1/4:ℝ))
def markedWindowConvolution (b:ℝ) (S:Set ℝ) (v:ℝ→ℝ≥0∞) (x:ℝ) : ℝ≥0∞ :=
  ∫⁻ t in S, markedWindowKernel b (x-t)*v t

private theorem wKernelMeas (b:ℝ) : Measurable (markedWindowKernel b) := by
  unfold markedWindowKernel markedAngularWeightedRadialKernel
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable) (by fun_prop) measurable_const

private theorem wJnn (s:ℝ) : 0≤J s :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
private theorem wJmeas : Measurable J := by unfold markedAngularWeightedRadialKernel; fun_prop

/-- The extra exponential is a bound only beyond unit distance. -/
private theorem wJtail {s:ℝ} (hs:1≤s) : J s ≤ c∞*Real.exp (-(1/2:ℝ)*s) := by
  have hp : 0<1-Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have he : (Real.exp (-s))^2 = Real.exp ((-2)*s) := by
    rw [pow_two,←Real.exp_add]; congr 1; ring
  have hz : Real.exp ((-2)*s) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have hc : Real.sqrt (1-Real.exp (-2)) ≤ Real.sqrt (1-Real.exp ((-2)*s)) :=
    Real.sqrt_le_sqrt (sub_le_sub_left hz 1)
  have hi := inv_anti₀ (Real.sqrt_pos.mpr hp) hc
  rw [←markedAngularWeightedRadialKernel_eq_packet (by linarith : 0<s),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le,Real.sqrt_inv,
    he,←mul_assoc,←Real.exp_add]
  rw [show s/2 + -s= -(1/2:ℝ)*s by ring,mul_comm c∞]
  exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le

private theorem wJint : IntegrableOn J (Ioi (0:ℝ)) := by
  have H := markedAngularWeightedRadialKernel_holder_bounds.1
  have H₁ : MemLp J (ENNReal.ofReal (4/3:ℝ)) (volume.restrict (Ioc 0 1)) :=
    H.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have Hd : IntegrableOn J (Ioc (0:ℝ) 1) := H₁.integrable (by norm_num)
  have Ht : IntegrableOn J (Ioi (1:ℝ)) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 1).const_mul c∞).mono'
    · exact wJmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with s hs
      rw [Real.norm_of_nonneg (wJnn s)]; exact wJtail (le_of_lt hs)
  rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
  exact Hd.union Ht

private theorem wCost_eq {b:ℝ} (hb:0≤b) :
    markedWindowCost b = 2*ENNReal.ofReal (∫ s in Ioi b,J s) := by
  let k := (Ici b).indicator (fun s:ℝ=>ENNReal.ofReal (J s))
  have hk : Measurable k := (ENNReal.measurable_ofReal.comp wJmeas).indicator measurableSet_Ici
  have two : markedWindowKernel b = fun s=>k s+k (-s) := by
    funext s
    rcases lt_trichotomy s 0 with hs|rfl|hs
    · have hnot : ¬b≤s := not_le.mpr (hs.trans_le hb)
      simp [markedWindowKernel,k,abs_of_neg hs,hnot,Set.indicator]
    · simp [markedWindowKernel,k,Set.indicator,markedAngularWeightedRadialKernel]
    · have hnot : ¬b≤-s := by linarith
      simp [markedWindowKernel,k,abs_of_pos hs,hnot,Set.indicator]
  rw [markedWindowCost,two,lintegral_add_left hk,lintegral_neg_eq_self,←two_mul]
  congr 1
  have hbint : IntegrableOn J (Ioi b) := wJint.mono_set (Ioi_subset_Ioi hb)
  have hci : IntegrableOn J (Ici b) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hbint
  rw [lintegral_indicator measurableSet_Ici]
  rw [←ofReal_integral_eq_lintegral_ofReal hci (.of_forall wJnn),integral_Ici_eq_integral_Ioi]

/-- At zero buffer the multiplier is finite, not necessarily small. A
positive exponential gain only applies when the observable really is
separated from the cutoff source. -/
theorem markedWindowCost_finite_and_tail :
    markedWindowCost 0 < ⊤ ∧ ∀ b:ℝ, 1≤b →
      markedWindowCost b ≤ ENNReal.ofReal (4*c∞*Real.exp (-b/2)) := by
  constructor
  · rw [wCost_eq le_rfl]
    finiteness
  · intro b hb
    have hh : IntegrableOn J (Ioi b) := wJint.mono_set (Ioi_subset_Ioi (by linarith))
    have ht := (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) b).const_mul c∞
    have h := setIntegral_mono_on hh ht measurableSet_Ioi fun s hs=>wJtail (hb.trans (le_of_lt hs))
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) b] at h
    rw [wCost_eq (by linarith : 0≤b)]
    calc
      _ = ENNReal.ofReal (2*(∫ s in Ioi b,J s)) := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [show -(1/2:ℝ)*b= -b/2 by ring] at h
        linarith [h])

private theorem wSchur (b:ℝ) (X S:Set ℝ) (g:ℝ→ℝ≥0∞)
    (hg:AEMeasurable g (volume.restrict S)) :
    eLpNorm (markedWindowConvolution b S g) 4 (volume.restrict X) ≤
      markedWindowCost b * eLpNorm g 4 (volume.restrict S) := by
  let k := fun x t:ℝ=>markedWindowKernel b (x-t)
  have hm : Measurable (Function.uncurry k) := (wKernelMeas b).comp (measurable_fst.sub measurable_snd)
  have hr (x:ℝ) : ∫⁻ t in S,k x t ≤ markedWindowCost b :=
    (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_left_eq_self (markedWindowKernel b) x)
  have hc (t:ℝ) : ∫⁻ x in X,k x t ≤ markedWindowCost b :=
    (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_right_eq_self (markedWindowKernel b) t)
  have H := TauCeti.eLpNorm_lintegral_mul_le (μ:=volume.restrict X) (ν:=volume.restrict S)
    hm.aemeasurable hg (p:=4) (by norm_num) (A:=markedWindowCost b) (B:=markedWindowCost b)
    (.of_forall hr) (.of_forall hc)
  rw [←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),sub_add_cancel,ENNReal.rpow_one] at H
  exact H

private theorem wRowMeas {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ} (A:MarkedAngularPhysicalHalf upper R F) :
    AEMeasurable (markedWindowRow A) (volume.restrict (Icc (-R/2) (R/2))) := by
  have hc : ContinuousOn (fun t=>markedAngularHalfDensityMoment upper R t (A.u t)^(1/4:ℝ))
    (Icc (-R/2) (R/2)) := A.momentCont.rpow_const (by intro x _; right; norm_num)
  exact ((ENNReal.continuous_ofReal.comp_continuousOn hc).aestronglyMeasurable measurableSet_Icc).aemeasurable

/-- Integrated RHS for the slice-mean-complement. The two rows are the
actual normalized reflection's forcing and value, not substitute scalar
sources. The separation is automatic at b=0; a positive b is not
postulated on an unbuffered endpoint band. The two convolutions on the
left are untruncated (distance 0); the gain on the right is proved. -/
theorem markedWindow_original_two_source_schur (upper:Bool) {R:ℝ}
    (U:MarkedAngularRadialCore (R/2))
    (AH:MarkedAngularPhysicalHalf upper R (fun x=>(U.hx x:Ang→ℂ)+Complex.I • U.hθ x))
    (AV:MarkedAngularPhysicalHalf upper R (fun x=>(U.h x:Ang→ℂ)))
    {X:Set ℝ} (hX:MeasurableSet X) {b:ℝ}
    (hsep:∀ x∈X, ∀ t∈markedWindowEdgeBands (R/2), b≤|x-t|) :
    let I:=Icc (-R/2) (R/2); let E:=markedWindowEdgeBands (R/2)
    eLpNorm (fun x=>markedWindowConvolution 0 I (markedWindowRow AH) x +
      2*markedWindowConvolution 0 E (markedWindowRow AV) x) 4 (volume.restrict X) ≤
      markedWindowCost 0*eLpNorm (markedWindowRow AH) 4 (volume.restrict I) +
      2*(markedWindowCost b*eLpNorm (markedWindowRow AV) 4 (volume.restrict E)) := by
  let I:=Icc (-R/2) (R/2)
  let E:=markedWindowEdgeBands (R/2)
  have hE : MeasurableSet E := measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have ei : E ⊆ I := fun t ht=>⟨by simpa only [neg_div] using ht.1.1,ht.1.2⟩
  let H:=markedWindowConvolution 0 I (markedWindowRow AH)
  let V:=markedWindowConvolution b E (markedWindowRow AV)
  have hsame (x:ℝ) (hx:x∈X) : markedWindowConvolution 0 E (markedWindowRow AV) x=V x := by
    apply setLIntegral_congr_fun hE
    intro t ht
    change markedWindowKernel 0 (x-t)*markedWindowRow AV t = markedWindowKernel b (x-t)*markedWindowRow AV t
    unfold markedWindowKernel
    rw [ite_eq_left (abs_nonneg _),ite_eq_left (hsep x hx t ht)]
  have hEq : (fun x=>H x+2*markedWindowConvolution 0 E (markedWindowRow AV) x)
       =ᵐ[volume.restrict X] H+(fun x=>2*V x) := by
    filter_upwards [ae_restrict_mem (μ:=volume) hX] with x hx
    change H x+2*markedWindowConvolution 0 E (markedWindowRow AV) x = H x+2*V x
    rw [hsame x hx]
  have hh := wSchur 0 X I (markedWindowRow AH) (wRowMeas AH)
  have hv := wSchur b X E (markedWindowRow AV) ((wRowMeas AV).mono_measure (Measure.restrict_mono ei le_rfl))
  change eLpNorm (fun x=>H x+2*markedWindowConvolution 0 E (markedWindowRow AV) x) 4 _ ≤ _
  rw [eLpNorm_congr_ae hEq]
  apply (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤4)).trans
  rw [eLpNorm_const_mul_ennreal_of_pos (by norm_num : (0:ℝ≥0∞)<4)]
  exact add_le_add hh (mul_le_mul_right hv 2)


local notation "τ" => (2 * Real.pi : ℝ)
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)
local notation "Cπ" => ((9/Real.pi)^(1/4:ℝ))
local notation "Dπ" => ((4*Real.pi)^(1/4:ℝ))

/-- The angular marginal of the literal (signed-half, centered radial
parameter) physical density, with no angular averaging or replacement
by a model weight. It is the radial measure for an angular sup. -/
def markedWindowPhysicalMass (upper:Bool) (R x:ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (0:ℝ) Real.pi, ENNReal.ofReal (markedLogAnnulusDensity upper 0 R (x/R+1/2,θ))

private theorem wOutDensity (upper:Bool) {R x:ℝ} (hR:0<R) (hh:Real.exp (-R)<1/8)
    (hx:x∈Icc (-R/2) (R/2)) :
    markedWindowPhysicalMass upper R x ≤
      ‖Dπ*(Real.exp (3*R/4)*markedAngularWindowWeight x)‖ₑ^(4:ℝ≥0∞).toReal := by
  let P:=Real.exp (3*R/4)
  let w:=markedAngularWindowWeight x
  have hp : 0<P := Real.exp_pos _
  have hw : 0<w := Real.exp_pos _
  have hd : 0≤Dπ := Real.rpow_nonneg (by positivity) _
  have hq : x/R+1/2∈Icc (0:ℝ) 1 := by
    constructor
    · have h: -(1/2:ℝ)≤x/R := (le_div_iff₀ hR).mpr (by linarith [hx.1]); linarith
    · have h:x/R≤(1/2:ℝ) := (div_le_iff₀ hR).mpr (by linarith [hx.2]); linarith
  have hc : R*((x/R+1/2)-1/2)=x := by field_simp [hR.ne']; ring
  have exp4 : (P*w)^4=(Real.exp (-3*R))⁻¹*Real.exp (-2*|x|) := by
    dsimp only [P,w,markedAngularWindowWeight]
    rw [←Real.exp_neg,←Real.exp_add,←Real.exp_nat_mul,←Real.exp_add]
    congr 1; push_cast; ring
  have up (θ:ℝ) (hz:θ∈Icc (0:ℝ) Real.pi) :
      markedLogAnnulusDensity upper 0 R (x/R+1/2,θ)≤4*(P*w)^4 := by
    have H:=(markedLogAnnulusDensity_eq_and_bounds upper 0 hR hh (q:=(x/R+1/2,θ)) ⟨hq,hz⟩).2.2
    simpa only [hc,exp4] using H
  have d4 : Dπ^4=4*Real.pi := by
    rw [←Real.rpow_mul_natCast (by positivity : 0≤4*Real.pi) (1/4:ℝ) 4]
    norm_num
  change _ ≤ ‖Dπ*(P*w)‖ₑ^(4:ℝ≥0∞).toReal
  rw [Real.eNorm_eq_ofReal (mul_nonneg hd (mul_nonneg hp.le hw.le)),
    ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,←ENNReal.ofReal_pow (by positivity : 0≤Dπ*(P*w))]
  calc
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) Real.pi,ENNReal.ofReal (4*(P*w)^4) :=
      setLIntegral_mono' measurableSet_Ioc fun θ hz=>ENNReal.ofReal_le_ofReal (up θ (Ioc_subset_Icc_self hz))
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,←ENNReal.ofReal_mul (by positivity : 0≤4*(P*w)^4)]
      congr 1; simp only [mul_pow,d4]; ring

private theorem wComplementNormContinuous :
    Continuous (fun z:C(Ang,ℂ)=>‖markedAngularSliceComplement z‖) := by
  let A:= (innerSL ℂ ((fourierBasis (T:=τ)) 0)).comp (ContinuousMap.toLp 2 Pθ ℂ)
  have read (z:C(Ang,ℂ)) : A z=∫ θ:Ang,z θ ∂Pθ := by
    let V:=ContinuousMap.toLp 2 Pθ ℂ z
    change inner ℂ ((fourierBasis (T:=τ)) 0) V=_
    rw [←HilbertBasis.repr_apply_apply,fourierBasis_repr,fourierCoeff_toLp]
    simp [fourierCoeff]
  have ha : Continuous (fun z:C(Ang,ℂ)=>∫ θ:Ang,z θ ∂Pθ) :=
    A.continuous.congr read
  exact (continuous_id.sub (ContinuousMap.continuous_const'.comp ha)).norm

private theorem wQuarter {upper:Bool} {R t:ℝ} {F:ℝ→Ang→ℂ}
    (A:MarkedAngularPhysicalHalf upper R F) (hR:0<R) (hh:Real.exp (-R)<1/8)
    (ht:t∈Icc (-R/2) (R/2))
    (left:∀ θ∈Ioo (0:ℝ) Real.pi,F t (θ:Ang)=A.u t θ)
    (right:∀ θ∈Ioo Real.pi τ,F t (θ:Ang)=starRingEnd ℂ (A.u t (τ-θ))) :
    (Real.exp (3*R/4)*markedAngularWindowWeight t)*lpNorm (F t) 4 Pθ ≤
    Cπ*markedAngularHalfDensityMoment upper R t (A.u t)^(1/4:ℝ) := by
  have Q:=markedAngular_reflected_measured_quarter upper hR hh ht (F t) (A.u t) left right
    (A.int₁ t ht) (A.int₂ t ht) (A.intH t ht) (A.intD t ht) (A.m4 t ht)
  let a:=markedAngularWindowWeight t
  have qa : a*Real.exp (|t|/2)=1 := by
    change Real.exp (-|t|/2)*Real.exp (|t|/2)=1
    rw [←Real.exp_add,show -|t|/2+|t|/2=(0:ℝ) by ring,Real.exp_zero]
  calc
    _ = a*(Real.exp (3*R/4)*lpNorm (F t) 4 Pθ) := by dsimp [a]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Q (Real.exp_pos _).le
    _ = _ := by rw [←mul_assoc,←mul_assoc,qa,one_mul]

private theorem wMeasuredEnvelope (upper:Bool) {R:ℝ} (hL:1≤R/2) (hh:Real.exp (-R)<1/8)
    (U:MarkedAngularRadialCore (R/2))
    (AH:MarkedAngularPhysicalHalf upper R (fun x=>(U.hx x:Ang→ℂ)+Complex.I • U.hθ x))
    (AV:MarkedAngularPhysicalHalf upper R (fun x=>(U.h x:Ang→ℂ)))
    (hplus:∀ t∈Icc (-R/2) (R/2), ∀ θ∈Icc (0:ℝ) Real.pi, U.h t (θ:Ang)=AV.u t θ)
    (hreal:∀ t∈Icc (-R/2) (R/2),(AV.u t 0).im=0 ∧ (AV.u t Real.pi).im=0)
    (hcut:∀ t∈Icc (-R/2) (R/2), |U.χ t|≤1 ∧ |U.dχ t|≤2 ∧ (|t|≤R/2-1 → U.dχ t=0))
    {x:ℝ} (hx:x∈Icc (-(R/2)+1) (R/2-1)) :
    let I:=Icc (-R/2) (R/2); let E:=markedWindowEdgeBands (R/2)
    ENNReal.ofReal ((Real.exp (3*R/4)*markedAngularWindowWeight x)*‖markedAngularSliceComplement (U.h x)‖) ≤
      ENNReal.ofReal Cπ*(markedWindowConvolution 0 I (markedWindowRow AH) x+
        2*markedWindowConvolution 0 E (markedWindowRow AV) x) := by
  classical
  let I:=Icc (-R/2) (R/2)
  let E:=markedWindowEdgeBands (R/2)
  let P:=Real.exp (3*R/4)
  let c:=ENNReal.ofReal Cπ
  let K (t:ℝ):=J |x-t|
  let rH (t:ℝ):=markedAngularHalfDensityMoment upper R t (AH.u t)^(1/4:ℝ)
  let rV (t:ℝ):=markedAngularHalfDensityMoment upper R t (AV.u t)^(1/4:ℝ)
  let fH (t:ℝ):=markedWindowKernel 0 (x-t)*markedWindowRow AH t
  let fV (t:ℝ):=markedWindowKernel 0 (x-t)*markedWindowRow AV t
  have hR : 0<R := by linarith
  have hP : 0≤P := (Real.exp_pos _).le
  have hC : 0≤Cπ := Real.rpow_nonneg (by positivity) _
  have nH (t:ℝ) : 0≤rH t := by
    refine Real.rpow_nonneg ?_ _
    apply intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
    intro θ; dsimp [markedLogAnnulusDensity]; positivity
  have nV (t:ℝ) : 0≤rV t := by
    refine Real.rpow_nonneg ?_ _
    apply intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
    intro θ; dsimp [markedLogAnnulusDensity]; positivity
  have hE : MeasurableSet E := measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have ei : E ⊆ I := fun t ht=>⟨by simpa only [neg_div] using ht.1.1,ht.1.2⟩
  have hI : Icc (-(R/2)) (R/2)=I := by dsimp [I]; rw [neg_div]
  have hflat (t:ℝ) (ht:t∈Icc (-(R/2)+1) (R/2-1)) : U.dχ t=0 := by
    have j:t∈I := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (hcut t j).2.2 (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
  have hN:= (markedAngular_floating_slice_complement_numerator U hL hflat
    (fun t ht=>AH.m4 t (by simpa only [neg_div] using ht)) x hx).2
  rw [hI] at hN
  have main (t:ℝ) (ht:t∈I) :
      ENNReal.ofReal P*markedAngularWindowInput U x t ≤ c*(fH t+2*E.indicator fV t) := by
    let w:=markedAngularWindowWeight t
    let u:=lpNorm ((U.hx t:Ang→ℂ)+Complex.I • U.hθ t) 4 Pθ
    let v:=lpNorm (U.h t:Ang→ℂ) 4 Pθ
    have hw : 0≤w := (Real.exp_pos _).le
    have hu : 0≤u := ENNReal.toReal_nonneg
    have hv : 0≤v := ENNReal.toReal_nonneg
    have hk : 0≤K t := wJnn _
    have H : (P*w)*u≤Cπ*rH t := wQuarter AH hR hh ht (AH.hl t ht) (AH.hr t ht)
    have vr (θ:ℝ) (hθ:θ∈Ico Real.pi τ) :
        U.h t (θ:Ang) = starRingEnd ℂ (AV.u t (τ-θ)) := by
      rcases hθ.1.eq_or_lt with he|hlt
      · subst θ
        rw [show τ-Real.pi=Real.pi by ring,hplus t ht Real.pi ⟨Real.pi_pos.le,le_rfl⟩]
        exact (Complex.conj_eq_iff_im.mpr (hreal t ht).2).symm
      · exact AV.hr t ht θ ⟨hlt,hθ.2⟩
    have V : (P*w)*v≤Cπ*rV t := wQuarter AV hR hh ht
      (fun θ hθ=>hplus t ht θ (Ioo_subset_Icc_self hθ)) (fun θ hθ=>vr θ ⟨hθ.1.le,hθ.2⟩)
    obtain ⟨cb,cd,cz⟩:=hcut t ht
    have aH : |U.χ t| *((P*w)*u)≤Cπ*rH t :=
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hP hw) hu) cb).trans H
    have aV : |U.dχ t| *((P*w)*v)≤2*(Cπ*E.indicator rV t) := by
      by_cases sh:t∈E
      · rw [indicator_of_mem sh]
        exact (mul_le_mul_of_nonneg_right cd (mul_nonneg (mul_nonneg hP hw) hv)).trans
          (mul_le_mul_of_nonneg_left V (by norm_num))
      · have d : ¬R/2-1≤|t| := fun ha=>sh ⟨hI.symm ▸ ht,ha⟩
        rw [cz (le_of_not_ge d),abs_zero,zero_mul,indicator_of_notMem sh,mul_zero,mul_zero]
    have rr : P*(K t*w*(|U.χ t| *u+|U.dχ t| *v)) ≤
        Cπ*(K t*rH t+2*(K t*E.indicator rV t)) := by
      calc
        _=K t*(|U.χ t| *((P*w)*u)+|U.dχ t| *((P*w)*v)) := by ring
        _≤K t*(Cπ*rH t+2*(Cπ*E.indicator rV t)) := mul_le_mul_of_nonneg_left (add_le_add aH aV) hk
        _=_ := by ring
    change ENNReal.ofReal P*ENNReal.ofReal (K t*w*(|U.χ t| *u+|U.dχ t| *v))≤_
    rw [←ENNReal.ofReal_mul hP]
    apply (ENNReal.ofReal_le_ofReal rr).trans_eq
    have hK : markedWindowKernel 0 (x-t)=ENNReal.ofReal (K t) := by simp [K,markedWindowKernel]
    change ENNReal.ofReal (Cπ*(K t*rH t+2*(K t*E.indicator rV t))) =
        ENNReal.ofReal Cπ*(fH t+2*E.indicator fV t)
    by_cases sh:t∈E
    · rw [indicator_of_mem sh,indicator_of_mem sh,ENNReal.ofReal_mul hC,
        ENNReal.ofReal_add (mul_nonneg hk (nH _))
          (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg hk (nV t))),ENNReal.ofReal_mul hk,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul hk]
      simp only [fH,fV,hK,markedWindowRow,rH,rV,ENNReal.ofReal_ofNat]
    · rw [indicator_of_notMem sh,indicator_of_notMem sh,mul_zero,mul_zero,add_zero,
        mul_zero,add_zero,ENNReal.ofReal_mul hC,ENNReal.ofReal_mul hk]
      simp only [fH,hK,markedWindowRow,rH]
  have hfH : AEMeasurable fH (volume.restrict I) :=
    (((wKernelMeas 0).comp (measurable_const.sub measurable_id)).aemeasurable).mul (wRowMeas AH)
  have mass : ENNReal.ofReal P*(∫⁻t in I,markedAngularWindowInput U x t) ≤
      c*((∫⁻ t in I,fH t)+2*∫⁻ t in E,fV t) := by
    calc
      _ ≤ ∫⁻ t in I,ENNReal.ofReal P*markedAngularWindowInput U x t := lintegral_const_mul_le _ _
      _ ≤ ∫⁻ t in I,c*(fH t+2*E.indicator fV t) := setLIntegral_mono' measurableSet_Icc main
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' hfH,
        lintegral_const_mul' _ _ (by norm_num),setLIntegral_indicator hE,inter_eq_left.mpr ei]
  change ENNReal.ofReal ((P*markedAngularWindowWeight x)*‖markedAngularSliceComplement (U.h x)‖)≤_
  rw [mul_assoc,ENNReal.ofReal_mul hP]
  exact (mul_le_mul_right hN (ENNReal.ofReal P)).trans mass


/-- Fourth-power radial norm of the angular sup after removing the literal
Haar mean at each x, in the angular marginal of the actual D measure.
The forcing norm is over the whole original interval and the uncentred
value norm only over its two cutoff bands. At b=0 there is no claimed
smallness; for b≥1 use markedWindowCost_finite_and_tail. -/
theorem markedAngular_original_inner_window_physical_value (upper:Bool) {R:ℝ}
    (hL:1≤R/2) (hh:Real.exp (-R)<1/8) (U:MarkedAngularRadialCore (R/2))
    (AH:MarkedAngularPhysicalHalf upper R (fun x=>(U.hx x:Ang→ℂ)+Complex.I • U.hθ x))
    (AV:MarkedAngularPhysicalHalf upper R (fun x=>(U.h x:Ang→ℂ)))
    (hplus:∀ t∈Icc (-R/2) (R/2), ∀ θ∈Icc (0:ℝ) Real.pi,U.h t (θ:Ang)=AV.u t θ)
    (hreal:∀ t∈Icc (-R/2) (R/2),(AV.u t 0).im=0 ∧ (AV.u t Real.pi).im=0)
    (hcut:∀ t∈Icc (-R/2) (R/2), |U.χ t|≤1 ∧ |U.dχ t|≤2 ∧ (|t|≤R/2-1 → U.dχ t=0))
    {X:Set ℝ} (hX:MeasurableSet X) (hXI:X ⊆ Icc (-(R/2)+1) (R/2-1))
    {b:ℝ} (hsep:∀ x∈X, ∀ t∈markedWindowEdgeBands (R/2),b≤|x-t|) :
    let I:=Icc (-R/2) (R/2); let E:=markedWindowEdgeBands (R/2)
    eLpNorm (fun x=>‖markedAngularSliceComplement (U.h x)‖) 4
        ((volume.restrict X).withDensity (markedWindowPhysicalMass upper R)) ≤
      ENNReal.ofReal ((36:ℝ)^(1/4:ℝ)) *
        (markedWindowCost 0*eLpNorm (markedWindowRow AH) 4 (volume.restrict I)+
          2*(markedWindowCost b*eLpNorm (markedWindowRow AV) 4 (volume.restrict E))) := by
  let I:=Icc (-R/2) (R/2); let E:=markedWindowEdgeBands (R/2)
  let μ:Measure ℝ:=volume.restrict X
  let a (x:ℝ):=Dπ*(Real.exp (3*R/4)*markedAngularWindowWeight x)
  let f (x:ℝ):=‖markedAngularSliceComplement (U.h x)‖
  let B:=fun x=>markedWindowConvolution 0 I (markedWindowRow AH) x+
    2*markedWindowConvolution 0 E (markedWindowRow AV) x
  let C:ℝ≥0∞:=ENNReal.ofReal ((36:ℝ)^(1/4:ℝ))
  have hR : 0<R := by linarith
  have xi : X ⊆ Icc (-(R/2)) (R/2) := fun x hx=>
    ⟨by linarith [(hXI hx).1], by linarith [(hXI hx).2]⟩
  have hU : ContinuousOn U.h X := fun x hx=>(U.hr x (xi hx)).continuousAt.continuousWithinAt
  have hf : AEStronglyMeasurable f μ :=
    (wComplementNormContinuous.comp_continuousOn hU).aestronglyMeasurable hX
  have ha : Continuous a := by
    change Continuous (fun x:ℝ=>Dπ*(Real.exp (3*R/4)*Real.exp (-|x|/2)))
    fun_prop
  have hdom : μ.withDensity (markedWindowPhysicalMass upper R) ≤
      μ.withDensity (fun x=>‖a x‖ₑ^(4:ℝ≥0∞).toReal) := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ:=volume) hX] with x hx
    exact wOutDensity upper hR hh (by simpa only [neg_div] using xi hx)
  have hc : Dπ*Cπ = (36:ℝ)^(1/4:ℝ) := by
    rw [←Real.mul_rpow (by positivity : 0≤4*Real.pi) (by positivity : 0≤9/Real.pi)]
    congr 1; field_simp [Real.pi_ne_zero]; norm_num
  have hD : 0≤Dπ := Real.rpow_nonneg (by positivity) _
  have pt (x:ℝ) (hx:x∈X) : ‖(a • f) x‖ₑ ≤ ‖C*B x‖ₑ := by
    have H:=wMeasuredEnvelope upper hL hh U AH AV hplus hreal hcut (hXI hx)
    have hax : 0≤a x := mul_nonneg hD (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    change ‖a x*f x‖ₑ≤‖C*B x‖ₑ
    rw [Real.eNorm_eq_ofReal (mul_nonneg hax (norm_nonneg _)),eNorm_eq_self]
    change ENNReal.ofReal ((Dπ*(Real.exp (3*R/4)*markedAngularWindowWeight x))*f x)≤_
    rw [mul_assoc,ENNReal.ofReal_mul hD]
    calc
      _ ≤ ENNReal.ofReal Dπ*(ENNReal.ofReal Cπ*B x) := mul_le_mul_right H _
      _ = C*B x := by rw [←mul_assoc,←ENNReal.ofReal_mul hD,hc]
  have Schur := markedWindow_original_two_source_schur upper U AH AV hX hsep
  change eLpNorm f 4 (μ.withDensity (markedWindowPhysicalMass upper R))≤C*_
  calc
    _ ≤ eLpNorm f 4 (μ.withDensity (fun x=>‖a x‖ₑ^(4:ℝ≥0∞).toReal)) := eLpNorm_mono_measure f hdom
    _ = eLpNorm (a • f) 4 μ :=
      (eLpNorm_smul_eq_eLpNorm_withDensity ha.aestronglyMeasurable hf (by norm_num : (4:ℝ≥0∞)≠⊤)).symm
    _ ≤ eLpNorm (fun x=>C*B x) 4 μ := by
      apply eLpNorm_mono_eNorm_ae (ha.aestronglyMeasurable.smul hf)
      filter_upwards [ae_restrict_mem (μ:=volume) hX] with x hx using pt x hx
    _ = C*eLpNorm B 4 μ := eLpNorm_const_mul_ennreal_of_pos (by norm_num : (0:ℝ≥0∞)<4)
    _ ≤ _ := mul_le_mul_right Schur C

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedWindowCost_finite_and_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedWindowCost_finite_and_tail

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedWindow_original_two_source_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedWindow_original_two_source_schur

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_original_inner_window_physical_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_original_inner_window_physical_value
