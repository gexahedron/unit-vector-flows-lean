module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierCutoffPackets
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Floating-centre numerator on the SAME fixed reflected smooth core.
There is one cutoff χ, not a recentered family. The constant mode is the
mean of the actual slice at x. This theorem only uses the reflected-core
data; obtaining them in an old physical gauge is a separate statement. -/
@[expose] public noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Interval Topology BigOperators
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
local notation "τ" => (2*Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local instance : Fact (0<τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)
local notation "J" => markedAngularWeightedRadialKernel

def markedAngularSliceComplement (u:C(Ang,ℂ)) : C(Ang,ℂ) :=
  u - ContinuousMap.const Ang (∫ θ:Ang,u θ ∂Pθ)

def markedAngularWindowWeight (x:ℝ) : ℝ := Real.exp (-|x|/2)

def markedAngularWindowInput {L:ℝ} (U:MarkedAngularRadialCore L) (x t:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (J |x-t| * markedAngularWindowWeight t *
    (|U.χ t| * lpNorm ((U.hx t:Ang→ℂ)+Complex.I • U.hθ t) 4 Pθ +
      |U.dχ t| * lpNorm (U.h t:Ang→ℂ) 4 Pθ))

private theorem float_cutoff_one {L x:ℝ} (U:MarkedAngularRadialCore L) (hL:1≤L)
    (hx:x∈Icc (-L+1) (L-1))
    (hflat:∀ t∈Icc (-L+1) (L-1),U.dχ t=0) : U.χ x=1 := by
  have h0:(0:ℝ)∈Icc (-L+1) (L-1) := ⟨by linarith,by linarith⟩
  have sub : uIcc 0 x ⊆ Icc (-L+1) (L-1) := by
    rcases le_total 0 x with hx'|hx'
    · rw [uIcc_of_le hx']; exact Icc_subset_Icc h0.1 hx.2
    · rw [uIcc_of_ge hx']; exact Icc_subset_Icc hx.1 h0.2
  have deriv (t:ℝ) (ht:t∈uIcc 0 x) : HasDerivAt U.χ 0 t := by
    have hh:=sub ht
    simpa only [hflat t hh] using U.hc t ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>(0:ℝ)) volume 0 x)
  rw [intervalIntegral.integral_zero,U.χ0] at eqn
  exact sub_eq_zero.mp eqn.symm

private theorem float_sum_lower {α:Type*} [MeasurableSpace α] (μ:Measure α)
    {ι:Type*} (F:Finset ι) (q:ι→α→ℝ≥0∞) :
    (∑ n∈F, ∫⁻ t,q n t ∂μ) ≤ ∫⁻ t, ∑ n∈F,q n t ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private def side {L:ℝ} (x:ℝ) (b:Bool) : Set ℝ :=
  if b then Ioc x L else Ioc (-L) x

private theorem sideMeas (L x:ℝ) (b:Bool) : MeasurableSet (side (L:=L) x b) := by
  cases b <;> exact measurableSet_Ioc

private theorem sideIn {L x:ℝ} (hx:x∈Icc (-L) L) (b:Bool) :
    side (L:=L) x b ⊆ Icc (-L) L := by
  intro t ht; cases b
  · exact ⟨ht.1.le,ht.2.trans hx.2⟩
  · exact ⟨hx.1.trans ht.1.le,ht.2⟩

private def damp {L:ℝ} (U:MarkedAngularRadialCore L) (x:ℝ) (b:Bool) (n:ℕ) (t:ℝ) : ℝ :=
  Real.exp (-|x-t|)^(n+1)*‖fourierCoeff (markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ t)
    (markedAngularHalfFreq b n)‖

private theorem dampNN {L:ℝ} (U:MarkedAngularRadialCore L) (x:ℝ) (b:Bool) (n:ℕ) (t:ℝ) :
    0≤damp U x b n t := mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (norm_nonneg _)

/-- The literal original signed radial coefficient, evaluated at the moving
centre x, using the old endpoints ±L (not those of a new centred neck). -/
private theorem float_coeff {L x:ℝ} (U:MarkedAngularRadialCore L) (hx:x∈Icc (-L) L)
    (hc:U.χ x=1) (b:Bool) (n:ℕ) :
    ENNReal.ofReal ‖fourierCoeff (U.h x) (markedAngularHalfFreq b n)‖ ≤
      ∫⁻ t in side (L:=L) x b,ENNReal.ofReal (damp U x b n t) := by
  let k:=markedAngularHalfFreq b n
  let e:=if b then L else -L
  let Z:=markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ
  let f:=fun t:ℝ=>(Real.exp ((k:ℝ)*(x-t)):ℂ)*fourierCoeff (Z t) k
  have hside : 0<k ∧ x≤e ∨ k<0 ∧ e≤x := by
    cases b
    · right; exact ⟨by change -((n:ℤ)+1)<0; omega,hx.1⟩
    · left; exact ⟨by change 0<(n:ℤ)+1; omega,hx.2⟩
  have he : U.χ e=0 := by cases b <;> first | exact U.χneg | exact U.χpos
  have sub : uIcc x e ⊆ Icc (-L) L := by
    cases b
    · change uIcc x (-L) ⊆ _; rw [uIcc_of_ge hx.1]; exact Icc_subset_Icc le_rfl hx.2
    · change uIcc x L ⊆ _; rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl
  have H := markedAngular_cutoff_signedMode U.h U.hx U.hθ U.χ U.dχ (k:=k) (x:=x) (e:=e)
    hside hc he (fun t ht=>U.hr t (sub ht)) (U.hr'.mono sub) (fun t ht=>U.hc t (sub ht))
    (U.hc'.mono sub) (fun t ht=>U.hd t (sub ht)) (fun t ht=>U.hi t (sub ht))
    (fun t ht=>U.hi' t (sub ht))
  change fourierCoeff (U.h x) k = if 0<k then -(∫ t in x..e,f t) else ∫ t in e..x,f t at H
  have eqInt : ENNReal.ofReal ‖fourierCoeff (U.h x) k‖ =
      ‖∫ t in side (L:=L) x b,f t‖ₑ := by
    rw [H]
    cases b
    · have hk : ¬0<k := by change ¬0< -((n:ℤ)+1); omega
      rw [ite_eq_right hk,show e = -L by rfl,show side (L:=L) x false = Ioc (-L) x by rfl,
        intervalIntegral.integral_of_le hx.1,ofReal_norm]
    · have hk : 0<k := by change 0<(n:ℤ)+1; omega
      rw [ite_eq_left hk,norm_neg,show e = L by rfl,show side (L:=L) x true = Ioc x L by rfl,
        intervalIntegral.integral_of_le hx.2,ofReal_norm]
  change ENNReal.ofReal ‖fourierCoeff (U.h x) k‖ ≤ _
  rw [eqInt]
  apply (eNorm_integral_le_lintegral_eNorm f).trans
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (sideMeas L x b)] with t ht
  have heq : (k:ℝ)*(x-t) = ((n+1:ℕ):ℝ)*(-|x-t|) := by
    cases b
    · have hp:t≤x := ht.2
      change ((-((n:ℤ)+1):ℤ):ℝ)*(x-t) = _
      rw [abs_of_nonneg (sub_nonneg.mpr hp)]
      push_cast; ring
    · have hp:x≤t := ht.1.le
      change ((((n:ℤ)+1):ℤ):ℝ)*(x-t) = _
      rw [abs_of_nonpos (sub_nonpos.mpr hp)]
      push_cast; ring
  apply le_of_eq
  rw [←ofReal_norm]
  congr 1
  change ‖(Real.exp ((k:ℝ)*(x-t)):ℂ)*fourierCoeff (Z t) k‖ =
    Real.exp (-|x-t|)^(n+1)*‖fourierCoeff (Z t) k‖
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,heq,Real.exp_nat_mul]

private theorem float_weight (x t:ℝ) :
    markedAngularWindowWeight x ≤ markedAngularWindowWeight t*Real.exp (|x-t|/2) := by
  unfold markedAngularWindowWeight
  rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
  have h:=abs_add_le (t-x) x
  rw [sub_add_cancel,abs_sub_comm t x] at h
  linarith

private theorem float_side {L x:ℝ} (U:MarkedAngularRadialCore L) (hx:x∈Icc (-L) L)
    (hc:U.χ x=1) (b:Bool) (S:Finset ℕ)
    (hH:∀ t∈Icc (-L) L, MemLp ((U.hx t:Ang→ℂ)+Complex.I • U.hθ t) 4 Pθ) :
    ENNReal.ofReal (markedAngularWindowWeight x*
      (∑ n∈S,‖fourierCoeff (U.h x) (markedAngularHalfFreq b n)‖)) ≤
      ∫⁻ t in side (L:=L) x b,markedAngularWindowInput U x t := by
  let A:=side (L:=L) x b
  let q:=fun n t=>ENNReal.ofReal (damp U x b n t)
  let w:=markedAngularWindowWeight
  have hs : (∑ n∈S,ENNReal.ofReal ‖fourierCoeff (U.h x) (markedAngularHalfFreq b n)‖) ≤
      ∫⁻ t in A, ∑ n∈S,q n t :=
    (Finset.sum_le_sum (fun n _=>float_coeff U hx hc b n)).trans (float_sum_lower _ S q)
  have hw : 0 ≤ markedAngularWindowWeight x := (Real.exp_pos _).le
  rw [ENNReal.ofReal_mul hw,ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  apply (mul_le_mul_right hs (ENNReal.ofReal (w x))).trans
  apply (lintegral_const_mul_le _ _).trans
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (sideMeas L x b),
    (Measure.ae_ne (volume.restrict A) x)] with t ht htx
  have hd : 0 < |x-t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm htx))
  have p := markedAngular_productRule_packet U.h U.hx U.hθ U.χ U.dχ (markedAngularHalfFreq b)
    S t hd (hH t (sideIn hx b ht))
  let V:=|U.χ t| * lpNorm ((U.hx t:Ang→ℂ)+Complex.I • U.hθ t) 4 Pθ +
    |U.dχ t| * lpNorm (U.h t:Ang→ℂ) 4 Pθ
  change Real.exp (|x-t|/2)*(∑ n∈S,damp U x b n t) ≤ J |x-t| *V at p
  change ENNReal.ofReal (w x)*(∑ n∈S,ENNReal.ofReal (damp U x b n t)) ≤
    ENNReal.ofReal (J |x-t| *w t*V)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun n _=>dampNN U x b n t),
    ←ENNReal.ofReal_mul hw]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (w t*Real.exp (|x-t|/2))*(∑ n∈S,damp U x b n t) :=
      mul_le_mul_of_nonneg_right (float_weight x t) (Finset.sum_nonneg fun n _=>dampNN U x b n t)
    _ = w t*(Real.exp (|x-t|/2)*(∑ n∈S,damp U x b n t)) := mul_assoc _ _ _
    _ ≤ w t*(J |x-t| *V) := mul_le_mul_of_nonneg_left p (Real.exp_pos _).le
    _ = _ := by ring


private theorem float_slice_coeff (u:C(Ang,ℂ)) :
    fourierCoeff (markedAngularSliceComplement u) 0=0 ∧
    ∀ k:ℤ, k≠0 → fourierCoeff (markedAngularSliceComplement u) k=fourierCoeff u k := by
  let m:=∫ θ:Ang,u θ ∂Pθ
  have hu : Integrable (u:Ang→ℂ) Pθ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · change fourierCoeff (fun θ:Ang=>u θ-m) 0=0
    simp [fourierCoeff,integral_sub hu (integrable_const _),m]
  · intro k hk
    have H : (markedAngularSliceComplement u:Ang→ℂ) =
        (u:Ang→ℂ)+(fun _=>-m) := funext fun θ=>sub_eq_add_neg _ _
    rw [H,fourierCoeff.add hu (integrable_const (-m)),Pi.add_apply,fourierCoeff_const]
    simp [hk]

private theorem float_freq_ne (b:Bool) (n:ℕ) : markedAngularHalfFreq b n≠0 := by
  cases b
  · change -((n:ℤ)+1)≠0; omega
  · change (n:ℤ)+1≠0; omega

/-- On every slice of the original plateau, with its OWN mean removed, the
weighted finite coefficient sum and continuous angular sup are bounded by
the one convolution of the two literal cutoff-forcing rows. The positive
and negative harmonics occupy disjoint radial source intervals; their
costs add to a single full-interval integral, not twice that integral.
No coefficient ODE, sample estimate, zero-mean hypothesis on U or
angular-reflection/gauge theorem is assumed. The signed physical data
caller supplies the same U and the actual uncentered source term. -/
theorem markedAngular_floating_slice_complement_numerator {L:ℝ} (U:MarkedAngularRadialCore L)
    (hL:1≤L) (hflat:∀ t∈Icc (-L+1) (L-1), U.dχ t=0)
    (hH:∀ t∈Icc (-L) L, MemLp ((U.hx t:Ang→ℂ)+Complex.I • U.hθ t) 4 Pθ)
    (x:ℝ) (hx:x∈Icc (-L+1) (L-1)) :
    let a:=markedAngularSliceComplement (U.h x)
    let B:=∫⁻ t in Icc (-L) L,markedAngularWindowInput U x t
    (∀ F:Finset ℤ, ENNReal.ofReal (markedAngularWindowWeight x*
      (∑ k∈F,‖fourierCoeff a k‖)) ≤ B) ∧ ENNReal.ofReal (markedAngularWindowWeight x*‖a‖)≤B := by
  classical
  let a:=markedAngularSliceComplement (U.h x)
  let c:=fun k:ℤ=>‖fourierCoeff a k‖
  let w:=markedAngularWindowWeight x
  let B:=∫⁻ t in Icc (-L) L,markedAngularWindowInput U x t
  change (∀ F:Finset ℤ,ENNReal.ofReal (w*(∑ k∈F,c k))≤B) ∧ ENNReal.ofReal (w*‖a‖)≤B
  have wx : 0<w := Real.exp_pos _
  have hxI : x∈Icc (-L) L := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hc:=float_cutoff_one U hL hx hflat
  have hC:=float_slice_coeff (U.h x)
  have hc0 : c 0=0 := by change ‖fourierCoeff (markedAngularSliceComplement (U.h x)) 0‖=0; rw [hC.1,norm_zero]
  have sideBound (b:Bool) (S:Finset ℕ) :
      ENNReal.ofReal (w*(∑ n∈S,c (markedAngularHalfFreq b n))) ≤
        ∫⁻ t in side (L:=L) x b,markedAngularWindowInput U x t := by
    have eqs : (∑ n∈S,c (markedAngularHalfFreq b n)) =
        ∑ n∈S,‖fourierCoeff (U.h x) (markedAngularHalfFreq b n)‖ :=
      Finset.sum_congr rfl fun n _=>congrArg norm (hC.2 _ (float_freq_ne b n))
    rw [eqs]
    exact float_side U hxI hc b S hH
  have total : (∫⁻ t in side (L:=L) x true, markedAngularWindowInput U x t) +
      (∫⁻ t in side (L:=L) x false, markedAngularWindowInput U x t) ≤ B := by
    change (∫⁻ t in Ioc x L,markedAngularWindowInput U x t)+
      (∫⁻ t in Ioc (-L) x,markedAngularWindowInput U x t) ≤
      ∫⁻ t in Icc (-L) L,markedAngularWindowInput U x t
    rw [add_comm,←lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hxI.1 hxI.2]
    exact lintegral_mono_set Ioc_subset_Icc_self
  have finite (F:Finset ℤ) : ENNReal.ofReal (w*(∑ k∈F,c k))≤B := by
    let Sp:=(F.filter (fun k:ℤ=>0<k)).image (fun k=>k.natAbs-1)
    let Sn:=(F.filter (fun k:ℤ=>k<0)).image (fun k=>k.natAbs-1)
    let A:=Sp.map (markedAngularHalfFreq true)
    let D:=Sn.map (markedAngularHalfFreq false)
    have hA (k:ℤ) (hk:k∈A) : 0<k := by
      obtain ⟨n,_,rfl⟩:=Finset.mem_map.mp hk
      change 0<(n:ℤ)+1; omega
    have hD (k:ℤ) (hk:k∈D) : k<0 := by
      obtain ⟨n,_,rfl⟩:=Finset.mem_map.mp hk
      change -((n:ℤ)+1)<0; omega
    have hdis : Disjoint A D := Finset.disjoint_left.mpr fun k a d=>(hA k a).not_gt (hD k d)
    have hzero : (0:ℤ)∉A∪D := by
      intro h; rcases Finset.mem_union.mp h with h|h
      · exact lt_irrefl _ (hA _ h)
      · exact lt_irrefl _ (hD _ h)
    have hsub : F⊆insert 0 (A∪D) := by
      intro k hk; cases k with
      | ofNat n =>
        cases n with
        | zero => simp
        | succ n =>
          have hp : (Int.ofNat n.succ)∈F.filter (fun j:ℤ=>0<j) := Finset.mem_filter.mpr
            ⟨hk,by change (0:ℤ)<(n.succ:ℤ); exact_mod_cast Nat.succ_pos n⟩
          have hs:=Finset.mem_image_of_mem (fun j:ℤ=>j.natAbs-1) hp
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_left
          apply Finset.mem_map.mpr
          exact ⟨n,by change n.succ-1∈Sp at hs; exact hs,by simp [markedAngularHalfFreq]⟩
      | negSucc n =>
        have hn : (Int.negSucc n)∈F.filter (fun j:ℤ=>j<0) := Finset.mem_filter.mpr ⟨hk,by omega⟩
        have hs:=Finset.mem_image_of_mem (fun j:ℤ=>j.natAbs-1) hn
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        apply Finset.mem_map.mpr
        exact ⟨n,by change n.succ-1∈Sn at hs; exact hs,by simp [markedAngularHalfFreq]; omega⟩
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg (f:=c) hsub (fun k _ _=>norm_nonneg _)
    rw [Finset.sum_insert hzero,hc0,zero_add,Finset.sum_union hdis] at hh
    simp only [A,D,Finset.sum_map] at hh
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh wx.le)).trans
    rw [mul_add,ENNReal.ofReal_add (mul_nonneg wx.le (Finset.sum_nonneg fun _ _=>norm_nonneg _))
      (mul_nonneg wx.le (Finset.sum_nonneg fun _ _=>norm_nonneg _))]
    exact (add_le_add (sideBound true Sp) (sideBound false Sn)).trans total
  refine ⟨finite,?_⟩
  by_cases ht:B=⊤
  · rw [ht]; exact le_top
  · have hf (F:Finset ℤ) : (∑ k∈F,c k) ≤ B.toReal/w := by
      apply (le_div_iff₀ wx).mpr
      simpa only [mul_comm] using (ENNReal.ofReal_le_iff_le_toReal ht).mp (finite F)
    have hs : ‖a‖≤B.toReal/w :=
      (ContinuousMap.norm_le_of_nonempty a).mpr fun θ=>markedAngular_sample_of_finiteCoefficientBound a hf θ
    apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
    simpa only [mul_comm] using (le_div_iff₀ wx).mp hs

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_floating_slice_complement_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_floating_slice_complement_numerator
