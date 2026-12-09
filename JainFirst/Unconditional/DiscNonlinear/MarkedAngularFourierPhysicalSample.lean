module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierCutoffPackets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierHalfMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional smooth-core scalar central readout. The reflection belongs
to each actual physical row and the original density is used before the
angular integration. The theorem does not construct an old W gauge, read
a completed field, or assert coercivity or an inverse. -/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped Interval Topology ComplexConjugate BigOperators
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)
local notation "J" => markedAngularWeightedRadialKernel
local notation "pH" => ENNReal.ofReal (4/3:ℝ)
local notation "Ctail" => (1-Real.exp (-2))^((-2)/3:ℝ)
local notation "C₀" => (3+((3/2:ℝ)*Ctail)*Real.exp ((-2)/3))^(3/4:ℝ)
local notation "C₁" => (((3/2:ℝ)*Ctail)^(3/4:ℝ)*Real.exp (1/2:ℝ))
local notation "Cπ" => (9/Real.pi)^(1/4:ℝ)

/-- No pointwise estimate is supplied. Every hypothesis here expresses a
literal scalar reflection, regularity, or finiteness of an actual row. -/
structure MarkedAngularPhysicalHalf (upper:Bool) (R:ℝ) (F:ℝ→Ang→ℂ) where
  u : ℝ → ℝ → ℂ
  hl : ∀ x ∈ Icc (-R/2) (R/2), ∀ θ ∈ Ioo (0:ℝ) Real.pi, F x (θ:Ang) = u x θ
  hr : ∀ x ∈ Icc (-R/2) (R/2), ∀ θ ∈ Ioo Real.pi τ, F x (θ:Ang) = conj (u x (τ-θ))
  m4 : ∀ x ∈ Icc (-R/2) (R/2), MemLp (F x) 4 Pθ
  int₁ : ∀ x ∈ Icc (-R/2) (R/2), IntervalIntegrable (fun θ:ℝ=>‖F x (θ:Ang)‖^4) volume 0 Real.pi
  int₂ : ∀ x ∈ Icc (-R/2) (R/2), IntervalIntegrable (fun θ:ℝ=>‖F x (θ:Ang)‖^4) volume Real.pi τ
  intH : ∀ x ∈ Icc (-R/2) (R/2), IntervalIntegrable (fun θ=>‖u x θ‖^4) volume 0 Real.pi
  intD : ∀ x ∈ Icc (-R/2) (R/2), IntervalIntegrable (fun θ=>
    markedLogAnnulusDensity upper 0 R (x/R+1/2,θ)*‖u x θ‖^4) volume 0 Real.pi
  momentCont : ContinuousOn (fun x=>markedAngularHalfDensityMoment upper R x (u x)) (Icc (-R/2) (R/2))

private def fourthRow {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ} (A:MarkedAngularPhysicalHalf upper R F) (x:ℝ) : ℝ :=
  markedAngularHalfDensityMoment upper R x (A.u x)^(1/4:ℝ)

private theorem fourthRow_nn {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ} (A:MarkedAngularPhysicalHalf upper R F) :
    ∀ x, 0≤markedAngularHalfDensityMoment upper R x (A.u x) := by
  intro x; apply intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
  intro θ; dsimp [markedLogAnnulusDensity]; positivity

private theorem fourthRow_cont {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ} (A:MarkedAngularPhysicalHalf upper R F) :
    ContinuousOn (fourthRow A) (Icc (-R/2) (R/2)) := by
  exact A.momentCont.rpow_const (by intro x _; right; norm_num)

private theorem fourthRow_sq₄ {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ} (A:MarkedAngularPhysicalHalf upper R F) (x:ℝ) :
    fourthRow A x ^ 4 = markedAngularHalfDensityMoment upper R x (A.u x) := by
  rw [fourthRow,←Real.rpow_natCast _ 4,← Real.rpow_mul (fourthRow_nn A x)]
  norm_num

/-- Fourth root of the actual, nonnormalised original half-sector integral. -/
def markedAngularOriginalHalfNorm {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ}
    (A:MarkedAngularPhysicalHalf upper R F) : ℝ :=
  (∫ x in (-R/2)..(R/2), markedAngularHalfDensityMoment upper R x (A.u x))^(1/4:ℝ)

private theorem sideMaps {a L:ℝ} (ha:0≤a) (haL:a≤L) (b:Bool) :
    MapsTo (markedAngularHalfTime b) (Icc a L) (Icc (-L) L) := by
  intro t ht; cases b
  · change -L≤-t ∧ -t≤L; constructor <;> linarith [ht.1,ht.2]
  · change -L≤t ∧ t≤L; exact ⟨by linarith [ht.1],ht.2⟩

private theorem sideCont (b:Bool) : Continuous (markedAngularHalfTime b) := by
  cases b
  · exact (continuous_neg : Continuous (fun t:ℝ => -t))
  · exact (continuous_id : Continuous (fun t:ℝ => t))

private theorem contFourLp {v:ℝ→ℝ} {a L:ℝ} (h:a≤L) (hv:ContinuousOn v (Icc a L)) :
    MemLp v 4 (volume.restrict (Ioc a L)) := by
  have hm : AEStronglyMeasurable v (volume.restrict (Ioc a L)) :=
    (hv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  apply (integrable_norm_rpow_iff (p:=4) hm (by norm_num) (by norm_num)).mp
  let w : ℝ→ℝ := fun x=>‖v x‖^((4:ENNReal).toReal)
  have hc : ContinuousOn w (uIcc a L) := by
    rw [uIcc_of_le h]
    exact hv.norm.rpow_const (fun _ _=>Or.inr ENNReal.toReal_nonneg)
  have hi : IntervalIntegrable w volume a L := hc.intervalIntegrable
  have hint : IntegrableOn w (Ioc a L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp hi
  exact hint.integrable

private theorem J_integrable {a L:ℝ} (ha:0≤a) (h:a≤L) :
    IntervalIntegrable J volume a L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  have sub : Ioc a L ⊆ Ioi (0:ℝ) := fun _ h => lt_of_le_of_lt ha h.1
  exact (markedAngularWeightedRadialKernel_holder_bounds.1.mono_measure
    (Measure.restrict_mono sub le_rfl)).integrable (by norm_num)

private theorem actualHolderHalf {upper:Bool} {R:ℝ} {F:ℝ→Ang→ℂ}
    (A:MarkedAngularPhysicalHalf upper R F) (b:Bool) {a:ℝ} (ha:0≤a) (haL:a≤R/2)
    {C:ℝ} (hC:0≤C) (hdual:eLpNorm J pH (volume.restrict (Ioi a)) ≤ ENNReal.ofReal C) :
    ∫ s in a..(R/2), J s * fourthRow A (markedAngularHalfTime b s) ≤ C*markedAngularOriginalHalfNorm A := by
  let L:=R/2; let ω:=markedAngularHalfTime b; let v:=fun s=>fourthRow A (ω s)
  let μ:=volume.restrict (Ioc a L)
  have hc : ContinuousOn v (Icc a L) := (fourthRow_cont A).comp (sideCont b).continuousOn (by
    simpa only [neg_div,L] using sideMaps ha haL b)
  have hv : MemLp v 4 μ := contFourLp haL hc
  have hm₁ : μ≤volume.restrict (Ioi a) := Measure.restrict_mono
    (show Ioc a L ⊆ Ioi a from fun _ hs=>hs.1) (le_rfl : (volume : Measure ℝ) ≤ volume)
  have hm₂ : μ≤volume.restrict (Ioi (0:ℝ)) := Measure.restrict_mono
    (show Ioc a L ⊆ Ioi (0:ℝ) from fun _ hs=>lt_of_le_of_lt ha hs.1)
    (le_rfl : (volume : Measure ℝ) ≤ volume)
  have hJ := markedAngularWeightedRadialKernel_holder_bounds.1.mono_measure hm₂
  have hJ₀ : ∀ s, 0≤J s := fun s=>div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hv₀ : ∀ s, 0≤v s := fun s=>Real.rpow_nonneg (fourthRow_nn A _) _
  have hJreal : (∫ s, J s ^ (4/3:ℝ) ∂μ)^(3/4:ℝ) ≤ C := by
    have d := (eLpNorm_mono_measure J hm₁).trans hdual
    rw [hJ.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at d
    simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤4/3), Real.norm_of_nonneg (hJ₀ _)] at d
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    convert d using 3; norm_num
  have hpq : Real.HolderConjugate (4/3) 4 := Real.holderConjugate_iff.mpr (by norm_num)
  have held := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq
    (Filter.Eventually.of_forall hJ₀) (Filter.Eventually.of_forall hv₀) hJ (by simpa using hv)
  have get : (∫ s, v s ^ (4:ℝ) ∂μ) ≤ ∫ x in (-R/2)..(R/2), markedAngularHalfDensityMoment upper R x (A.u x) := by
    let m:=fun x=>markedAngularHalfDensityMoment upper R x (A.u x)
    have hrow : (fun s=>v s^(4:ℝ)) = fun s=>m (ω s) := by
      funext s; simpa [v,m] using fourthRow_sq₄ A (ω s)
    rw [hrow,←intervalIntegral.integral_of_le haL]
    have hL : 0≤L := ha.trans haL
    have hIc : IntervalIntegrable m volume (-L) L := (by
      simpa only [uIcc_of_le (by linarith : -L≤L),L,neg_div] using A.momentCont :
        ContinuousOn m (uIcc (-L) L)).intervalIntegrable
    have nn : (0:ℝ→ℝ) ≤ᵐ[volume.restrict (Ioc (-L) L)] m :=
      Filter.Eventually.of_forall (fourthRow_nn A)
    cases b
    · change (∫ s in a..L, m (-s)) ≤ ∫ s in (-R/2)..(R/2), m s
      rw [intervalIntegral.integral_comp_neg]
      simpa only [L,neg_div] using intervalIntegral.integral_mono_interval
        (le_rfl : -L≤-L) (neg_le_neg haL) (by linarith : -a≤L) nn hIc
    · change (∫ s in a..L, m s) ≤ ∫ s in (-R/2)..(R/2), m s
      simpa only [L,neg_div] using intervalIntegral.integral_mono_interval
        (by linarith : -L≤a) haL le_rfl nn hIc
  have nv : 0≤∫ s, v s^(4:ℝ) ∂μ := integral_nonneg fun _=>Real.rpow_nonneg (hv₀ _) _
  have hg := Real.rpow_le_rpow nv get (by norm_num : (0:ℝ)≤1/4)
  change ∫ s in a..L,J s*v s ≤ _
  rw [intervalIntegral.integral_of_le haL]
  calc
    _ ≤ (∫ s,J s^(4/3:ℝ) ∂μ)^(3/4:ℝ)*(∫ s,v s^(4:ℝ) ∂μ)^(1/4:ℝ) := by
      convert held using 2; norm_num
    _ ≤ _ := mul_le_mul hJreal hg (Real.rpow_nonneg nv _) hC

private theorem sumSigns {f:ℤ→ℝ} (hf:∀ k,0≤f k) (hz:f 0=0) {B:ℝ}
    (hh:∀ b S, (∑ n ∈ S, f (markedAngularHalfFreq b n))≤B) (F:Finset ℤ) :
    ∑ k ∈ F,f k ≤ 2*B := by
  classical
  let S:=F.image (fun k:ℤ=>k.natAbs-1)
  let A:=S.map (markedAngularHalfFreq true)
  let D:=S.map (markedAngularHalfFreq false)
  have hA (k:ℤ) (hk:k∈A) : 0<k := by
    obtain ⟨n,_,rfl⟩:=Finset.mem_map.mp hk
    change 0<(n:ℤ)+1; omega
  have hD (k:ℤ) (hk:k∈D) : k<0 := by
    obtain ⟨n,_,rfl⟩:=Finset.mem_map.mp hk
    change -((n:ℤ)+1)<0; omega
  have hdis : Disjoint A D := Finset.disjoint_left.mpr fun k a d => (hA k a).not_gt (hD k d)
  have hzero : (0:ℤ)∉A∪D := by
    intro h; rcases Finset.mem_union.mp h with h|h
    · exact lt_irrefl _ (hA _ h)
    · exact lt_irrefl _ (hD _ h)
  have hsub : F⊆insert 0 (A∪D) := by
    intro k hk
    have hs : k.natAbs-1∈S := Finset.mem_image_of_mem _ hk
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ n =>
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        apply Finset.mem_map.mpr
        exact ⟨n, by change n.succ-1 ∈ S at hs; exact hs, by simp [markedAngularHalfFreq]⟩
    | negSucc n =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      apply Finset.mem_map.mpr
      exact ⟨n,by simpa using hs,by simp [markedAngularHalfFreq]; omega⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _=>hf k)
  rw [Finset.sum_insert hzero,hz,zero_add,Finset.sum_union hdis] at h
  have hboth := add_le_add (hh true S) (hh false S)
  simp only [A,D,Finset.sum_map] at h
  linarith

/-- The nonzero angular central sample from both compact radial exits on an
already genuinely reflected smooth traced core. Uses the actual half
sector for value and forcing, both real traces of h (not of H), and the
literal angular mean subtraction of the actual central uncentred scalar z.
The whole spectral estimate is an output, not a hypothesis. The caller
must separately realize h in the verified old brane frame and identify
the physical differential; this lemma does not claim either one. -/
theorem markedAngular_reflected_physical_finite_sample (upper:Bool) {R:ℝ}
    (hL:2≤R/2) (hhead:Real.exp (-R)<1/8) (U:MarkedAngularRadialCore (R/2))
    (AH : MarkedAngularPhysicalHalf upper R (fun x=>(U.hx x:Ang→ℂ)+Complex.I • U.hθ x))
    (AV : MarkedAngularPhysicalHalf upper R (fun x=>(U.h x:Ang→ℂ)))
    (hplus : ∀ x ∈ Icc (-R/2) (R/2), ∀ θ ∈ Icc (0:ℝ) Real.pi, U.h x (θ:Ang)=AV.u x θ)
    (hreal : ∀ x ∈ Icc (-R/2) (R/2), (AV.u x 0).im=0 ∧ (AV.u x Real.pi).im=0)
    (z:C(Ang,ℂ)) (hcenter : ∀ θ, U.h 0 θ=z θ-(∫ b : Ang,z b ∂Pθ))
    (hcut : ∀ x ∈ Icc (-R/2) (R/2), |U.χ x|≤1 ∧ |U.dχ x|≤2 ∧
      (|x|≤R/2-1 → U.dχ x=0))
    (hcompact : ∀ x ∈ Icc (-R/2) (R/2), R/2-1/4≤|x| → U.χ x=0) :
    let M:=2*Cπ*(C₀*markedAngularOriginalHalfNorm AH+
      2*C₁*Real.exp (-R/4)*markedAngularOriginalHalfNorm AV)
    (∀ K:Finset ℤ, Real.exp (3*R/4)*(∑ k ∈ K, ‖fourierCoeff (U.h 0) k‖)≤M) ∧
    ∀ θ:Ang, Real.exp (3*R/4)*‖U.h 0 θ‖ ≤ M := by
  classical
  let L:=R/2
  let a:=L-1
  let P:=Real.exp (3*R/4)
  have hR : 0<R := by linarith
  have hp : 0<P := Real.exp_pos _
  have hL₀ : 0≤L := by dsimp [L]; linarith
  have ha : 0≤a := by dsimp [a,L]; linarith
  have haL : a≤L := by dsimp [a]; linarith
  have hJ0 (s:ℝ) : 0≤J s := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hbase : 0<1-Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hct : 0≤Ctail := Real.rpow_nonneg hbase.le _
  have hC₀ : 0≤C₀ := Real.rpow_nonneg (by positivity) _
  have hC₁ : 0≤C₁*Real.exp (-R/4) := by positivity
  have hCπ : 0≤Cπ := by positivity
  have hCtail : eLpNorm J pH (volume.restrict (Ioi a)) ≤ ENNReal.ofReal (C₁*Real.exp (-R/4)) := by
    have H := markedAngularWeightedRadialKernel_holder_bounds.2.2 L hL
    have he : -L/2 = -R/4 := by dsimp [L]; ring
    simpa only [he] using H
  let RHS:=Cπ*(C₀*markedAngularOriginalHalfNorm AH+
      2*(C₁*Real.exp (-R/4))*markedAngularOriginalHalfNorm AV)
  let c:=fun k:ℤ=>‖fourierCoeff (U.h 0) k‖
  have cc0 : c 0=0 := by
    have iz : Integrable (z:Ang→ℂ) Pθ :=
      z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have H : (U.h 0:Ang→ℂ) = fun θ=>z θ-(∫ b:Ang,z b ∂Pθ) := funext hcenter
    simp [c,H,fourierCoeff,integral_sub iz (integrable_const _)]
  have Hb (b:Bool) (F:Finset ℕ) :
      P*(∑ n ∈ F, c (markedAngularHalfFreq b n))≤RHS := by
    let ω:=markedAngularHalfTime b
    let e:=markedAngularHalfFreq b
    let Z:=markedAngularCutForcing U.χ U.dχ U.h U.hx U.hθ
    let f:=fun s:ℝ=>∑ n ∈ F, Real.exp (-s)^(n+1)*‖fourierCoeff (Z (ω s)) (e n)‖
    let vh:=fun s=>fourthRow AH (ω s); let vv:=fun s=>fourthRow AV (ω s)
    let T:=Ioc a L
    let jh:=fun s=>J s*vh s
    let jv:=fun s=>J s*vv s
    let g:=fun s=>Cπ*(jh s+2*T.indicator jv s)
    have im : MapsTo ω (Icc 0 L) (Icc (-R/2) (R/2)) := by
      simpa only [L,neg_div] using sideMaps (a:=0) le_rfl hL₀ b
    have cH : ContinuousOn vh (uIcc 0 L) := by
      rw [uIcc_of_le hL₀]; exact (fourthRow_cont AH).comp (sideCont b).continuousOn im
    have cV : ContinuousOn vv (uIcc 0 L) := by
      rw [uIcc_of_le hL₀]; exact (fourthRow_cont AV).comp (sideCont b).continuousOn im
    have iH : IntegrableOn jh (Ioc 0 L) := ((J_integrable le_rfl hL₀).mul_continuousOn cH).1
    have iV : IntegrableOn jv (Ioc 0 L) := ((J_integrable le_rfl hL₀).mul_continuousOn cV).1
    have it : IntegrableOn (T.indicator jv) (Ioc 0 L) := iV.indicator measurableSet_Ioc
    have ig : IntegrableOn g (Ioc 0 L) := (iH.add (it.const_mul 2)).const_mul _
    have nV (s:ℝ) : 0≤jv s := mul_nonneg (hJ0 _) (Real.rpow_nonneg (fourthRow_nn AV _) _)
    have Hs (s:ℝ) (hs : s ∈ Ioc 0 L) : P*f s≤g s := by
      let x:=ω s
      have hx:=im (Ioc_subset_Icc_self hs)
      have ax : |x|=s := by cases b <;> simp [x,ω,markedAngularHalfTime,abs_of_pos hs.1]
      have h := markedAngular_productRule_packet U.h U.hx U.hθ U.χ U.dχ e F x hs.1 (AH.m4 x hx)
      have hA := markedAngular_reflected_measured_quarter upper hR hhead hx _ _ (AH.hl x hx) (AH.hr x hx)
        (AH.int₁ x hx) (AH.int₂ x hx) (AH.intH x hx) (AH.intD x hx) (AH.m4 x hx)
      have vr (θ:ℝ) (hθ:θ∈Ico Real.pi τ) :
          U.h x (θ:Ang) = conj (AV.u x (τ-θ)) := by
        rcases hθ.1.eq_or_lt with he|hlt
        · subst θ
          rw [show τ-Real.pi=Real.pi by ring, hplus x hx Real.pi ⟨Real.pi_pos.le,le_rfl⟩]
          exact (Complex.conj_eq_iff_im.mpr (hreal x hx).2).symm
        · exact AV.hr x hx θ ⟨hlt,hθ.2⟩
      have hB := markedAngular_reflected_measured_quarter upper hR hhead hx _ _
        (fun θ hθ=>hplus x hx θ (Ioo_subset_Icc_self hθ))
        (fun θ hθ=>vr θ ⟨hθ.1.le,hθ.2⟩)
        (AV.int₁ x hx) (AV.int₂ x hx) (AV.intH x hx) (AV.intD x hx) (AV.m4 x hx)
      rw [ax] at hA hB
      let u:=lpNorm ((U.hx x:Ang→ℂ)+Complex.I • U.hθ x) 4 Pθ
      let v:=lpNorm (U.h x:Ang→ℂ) 4 Pθ
      let ex:=Real.exp (s/2)
      change ex*f s ≤ J s*(|U.χ x| * u+|U.dχ x| * v) at h
      change P*u ≤ ex*Cπ*vh s at hA
      change P*v ≤ ex*Cπ*vv s at hB
      obtain ⟨cb,cd,cz⟩:=hcut x hx
      have qa : |U.χ x| * (P*u) ≤ ex*Cπ*vh s :=
        (mul_le_of_le_one_left (mul_nonneg hp.le (show 0≤u from ENNReal.toReal_nonneg)) cb).trans hA
      have qb : |U.dχ x| * (P*v) ≤ ex*Cπ*(2*T.indicator vv s) := by
        by_cases sh:a<s
        · rw [indicator_of_mem (show s∈T from ⟨sh,hs.2⟩)]
          calc
            _ ≤ 2*(P*v) := mul_le_mul_of_nonneg_right cd (mul_nonneg hp.le (show 0≤v from ENNReal.toReal_nonneg))
            _ ≤ 2*(ex*Cπ*vv s) := mul_le_mul_of_nonneg_left hB (by norm_num)
            _ = _ := by ring
        · have hz:=cz (by rw [ax]; exact le_of_not_gt sh)
          rw [hz,abs_zero,zero_mul,indicator_of_notMem (fun z:s∈T=>sh z.1)]
          simp
      have sep : J s*T.indicator vv s = T.indicator jv s := by
        by_cases z:s∈T <;> simp [z,jv]
      apply le_of_mul_le_mul_left (a:=ex) _ (Real.exp_pos _)
      calc
        ex*(P*f s)=P*(ex*f s) := by ring
        _ ≤ P*(J s*(|U.χ x| * u+|U.dχ x| * v)) := mul_le_mul_of_nonneg_left h hp.le
        _ = J s*(|U.χ x| * (P*u)+|U.dχ x| * (P*v)) := by ring
        _ ≤ J s*(ex*Cπ*vh s+ex*Cπ*(2*T.indicator vv s)) :=
          mul_le_mul_of_nonneg_left (add_le_add qa qb) (hJ0 _)
        _ = ex*g s := by dsimp only [g,jh]; rw [←sep]; ring
    have hcomp := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 L))
      (Filter.Eventually.of_forall (fun s=>mul_nonneg hp.le (Finset.sum_nonneg fun _ _=>by positivity)))
      ig ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall Hs))
    have Ts : T ⊆ Ioc (0:ℝ) L := fun s hs=>⟨lt_of_le_of_lt ha hs.1,hs.2⟩
    have c0 := actualHolderHalf AH b (a:=0) le_rfl hL₀ hC₀ markedAngularWeightedRadialKernel_holder_bounds.2.1
    have c1 := actualHolderHalf AV b (a:=a) ha haL hC₁ hCtail
    change ∫ s in (0:ℝ)..L,jh s ≤ _ at c0
    change ∫ s in a..L,jv s ≤ _ at c1
    rw [intervalIntegral.integral_of_le hL₀] at c0
    rw [intervalIntegral.integral_of_le haL] at c1
    have gt : (∫ s in Ioc (0:ℝ) L,T.indicator jv s) = ∫ s in T,jv s := by
      rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ts]
    have Ho : P*(∫ s in Ioc (0:ℝ) L,f s) ≤ RHS := by
      change (∫ s in Ioc (0:ℝ) L,P*f s) ≤ ∫ s in Ioc (0:ℝ) L,Cπ*(jh s+2*T.indicator jv s) at hcomp
      rw [integral_const_mul,integral_const_mul,integral_add iH (it.const_mul 2),integral_const_mul,gt] at hcomp
      exact hcomp.trans (mul_le_mul_of_nonneg_left (add_le_add c0
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left c1 (by norm_num : (0:ℝ)≤2))) hCπ)
    have en : U.χ (-L)=0 := hcompact (-L)
      ⟨by dsimp [L]; linarith,by dsimp [L]; linarith⟩
      (by rw [abs_neg,abs_of_nonneg hL₀]; dsimp [L]; linarith)
    have ep : U.χ L=0 := hcompact L
      ⟨by dsimp [L]; linarith,le_rfl⟩
      (by rw [abs_of_nonneg hL₀]; dsimp [L]; linarith)
    have tr:=markedAngular_radial_finite_transfer hL₀ {U with χneg:=en,χpos:=ep} b F
    rw [intervalIntegral.integral_of_le hL₀] at tr
    exact (mul_le_mul_of_nonneg_left tr hp.le).trans Ho
  have Hz (K:Finset ℤ) : (∑ k∈K,c k)≤2*(RHS/P) := by
    apply sumSigns (fun k=>norm_nonneg _) cc0 _ K
    intro b S; apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using Hb b S
  have finish (x:ℝ) (hx:x≤2*(RHS/P)) : P*x≤2*Cπ*(C₀*markedAngularOriginalHalfNorm AH+
      2*C₁*Real.exp (-R/4)*markedAngularOriginalHalfNorm AV) := by
    calc
      _ ≤ P*(2*(RHS/P)) := mul_le_mul_of_nonneg_left hx hp.le
      _ = _ := by dsimp only [RHS]; field_simp [hp.ne']
  exact ⟨fun K=>finish _ (Hz K),fun θ=>finish _ (markedAngular_sample_of_finiteCoefficientBound (U.h 0) Hz θ)⟩
end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_physical_finite_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_physical_finite_sample
