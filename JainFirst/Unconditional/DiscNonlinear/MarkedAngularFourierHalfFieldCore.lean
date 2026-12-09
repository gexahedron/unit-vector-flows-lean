module

public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierReflectedStrongJets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierCutoffPackets
public import JainFirst.Unconditional.DiscNonlinear.MarkedAngularFourierRetainedCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Construct the original scalar Fourier radial core from one unreflected
half-field, its two partials and its real trace. The angular derivative can
jump at the two rays. Only the radial channel is put into a continuous
circle space; the angular channel is sent directly to probability-Haar L².
This is not a choice of gauge or a geometric inverse. -/

@[expose] public noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Interval Topology ComplexConjugate
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local notation "K" => Icc (0:ℝ) Real.pi
local instance : Fact (0 < τ) := ⟨by positivity⟩
local notation "Pθ" => (@AddCircle.haarAddCircle τ _)

/-- The existing right angular jet applied to a continuous closed-half
profile. The projection is the identity on every argument actually read. -/
def markedReflectAngularRow (A:C(K,ℂ)) : Ang→ℂ :=
  markedReflectAngularJet (fun z=>A (Set.projIcc 0 Real.pi Real.pi_pos.le z))

private theorem angularRow_read (d:ℝ→ℂ) (hd:ContinuousOn d K) :
    markedReflectAngularRow (ContinuousMap.mkD (Set.domRestrict K d) (0:C(K,ℂ))) =
      markedReflectAngularJet d := by
  funext t
  let z:=AddCircle.equivIco τ 0 t
  have hz : (z:ℝ)∈Ico (0:ℝ) τ := by simpa only [zero_add] using z.property
  have ht : ((z:ℝ):Ang)=t := AddCircle.coe_equivIco
  rw [←ht]
  unfold markedReflectAngularRow markedReflectAngularJet
  rw [AddCircle.liftIco_zero_coe_apply hz,AddCircle.liftIco_zero_coe_apply hz]
  by_cases h : (z:ℝ)<Real.pi
  · have H : (z:ℝ)∈K := ⟨hz.1,h.le⟩
    rw [ite_eq_left h,ite_eq_left h]
    change (ContinuousMap.mkD (Set.domRestrict K d) (0:C(K,ℂ)))
      (Set.projIcc 0 Real.pi Real.pi_pos.le (z:ℝ)) = d (z:ℝ)
    rw [Set.projIcc_of_mem Real.pi_pos.le H,ContinuousMap.mkD_apply_of_continuousOn hd]
  · have H : τ-(z:ℝ)∈K := ⟨by linarith [hz.2],by linarith [le_of_not_gt h]⟩
    rw [ite_eq_right h,ite_eq_right h]
    change -conj ((ContinuousMap.mkD (Set.domRestrict K d) (0:C(K,ℂ)))
      (Set.projIcc 0 Real.pi Real.pi_pos.le (τ-(z:ℝ)))) = -conj (d (τ-(z:ℝ)))
    rw [Set.projIcc_of_mem Real.pi_pos.le H,ContinuousMap.mkD_apply_of_continuousOn hd]

private theorem angularRow_measurable (A:C(K,ℂ)) : Measurable (markedReflectAngularRow A) := by
  let z:Ang→ℝ:=fun t=>(AddCircle.equivIco τ 0 t:ℝ)
  let c:ℝ→K:=Set.projIcc 0 Real.pi Real.pi_pos.le
  have hz:Measurable z:=measurable_subtype_coe.comp (AddCircle.measurableEquivIco τ 0).measurable
  have hc:Measurable c:=(continuous_projIcc (h:=Real.pi_pos.le)).measurable
  change Measurable (fun t:Ang=>if z t<Real.pi then A (c (z t)) else -conj (A (c (τ-z t))))
  exact (A.continuous.measurable.comp (hc.comp hz)).ite (measurableSet_lt hz measurable_const)
    ((Complex.continuous_conj.measurable.comp
      (A.continuous.measurable.comp (hc.comp (measurable_const.sub hz)))).neg)

private theorem angularRow_bound (A:C(K,ℂ)) (t:Ang) : ‖markedReflectAngularRow A t‖≤‖A‖ := by
  let z : ℝ:=(AddCircle.equivIco τ 0 t:ℝ)
  let c:ℝ→K:=Set.projIcc 0 Real.pi Real.pi_pos.le
  change ‖if z<Real.pi then A (c z) else -conj (A (c (τ-z)))‖≤‖A‖
  by_cases h:z<Real.pi
  · rw [ite_eq_left h]; exact A.norm_coe_le_norm _
  · rw [ite_eq_right h,norm_neg,Complex.norm_conj]; exact A.norm_coe_le_norm _

private theorem angularRow_diff (A B:C(K,ℂ)) (t:Ang) :
    ‖(markedReflectAngularRow A - markedReflectAngularRow B) t‖ ≤ dist A B := by
  let z : ℝ:=(AddCircle.equivIco τ 0 t:ℝ)
  let c:ℝ→K:=Set.projIcc 0 Real.pi Real.pi_pos.le
  change ‖(if z<Real.pi then A (c z) else -conj (A (c (τ-z)))) -
    (if z<Real.pi then B (c z) else -conj (B (c (τ-z))))‖ ≤ dist A B
  by_cases h:z<Real.pi
  · simpa only [ite_eq_left h,←dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f:=A) (g:=B) (c z))
  · rw [ite_eq_right h,ite_eq_right h,←dist_eq_norm,dist_neg_neg,Complex.dist_conj_conj]
    exact ContinuousMap.dist_apply_le_dist (f:=A) (g:=B) _

/-- Bounded measurable, not necessarily continuous at either seam. -/
theorem markedReflectAngularRow_memLp (A:C(K,ℂ)) (p:ℝ≥0∞) :
    MemLp (markedReflectAngularRow A) p Pθ :=
  MemLp.of_bound (angularRow_measurable A).aestronglyMeasurable ‖A‖
    (Eventually.of_forall (angularRow_bound A))

def markedReflectAngularLp (A:C(K,ℂ)) : Lp ℂ 2 Pθ :=
  (markedReflectAngularRow_memLp A 2).toLp (markedReflectAngularRow A)

private theorem angularLp_coe (A:C(K,ℂ)) : (markedReflectAngularLp A:Ang→ℂ) =ᵐ[Pθ]
    markedReflectAngularRow A := (markedReflectAngularRow_memLp A 2).coeFn_toLp

/-- The probability normalization is essential for the constant one. -/
theorem markedReflectAngularLp_nonexpanding :
    LipschitzWith 1 markedReflectAngularLp := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  have hb : eLpNorm (markedReflectAngularRow A - markedReflectAngularRow B) 2 Pθ ≤
      ENNReal.ofReal (dist A B) := by
    have H:=eLpNorm_le_of_ae_bound (p:=2) (μ:=Pθ)
      ((angularRow_measurable A).sub (angularRow_measurable B)).aestronglyMeasurable
      (Eventually.of_forall (angularRow_diff A B))
    simpa using H
  rw [dist_eq_norm]
  change ‖(markedReflectAngularRow_memLp A 2).toLp (markedReflectAngularRow A) -
    (markedReflectAngularRow_memLp B 2).toLp (markedReflectAngularRow B)‖ ≤ _
  rw [← MemLp.toLp_sub,Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal dist_nonneg,NNReal.coe_one,one_mul] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb)

private theorem angularRow_interval (A:C(K,ℂ)) (a b:ℝ) :
    IntervalIntegrable (fun θ:ℝ=>markedReflectAngularRow A (θ:Ang)) volume a b := by
  have hc:IntervalIntegrable (fun _:ℝ=>‖A‖) volume a b:=intervalIntegrable_const
  exact hc.mono_fun' ((angularRow_measurable A).comp AddCircle.measurable_mk').aestronglyMeasurable
    (Eventually.of_forall (fun t:ℝ=>angularRow_bound A (t:Ang)))

/-- Right derivatives of the genuine reflected half field require only the
original inward derivative at each ray. The auxiliary affine continuation below
is confined to this proof: the reflected value never reads it off the half interval. -/
theorem markedAngular_reflected_right_angular_jet_of_within (f d:ℝ→ℂ)
    (hf:ContinuousOn f K) (h₀:conj (f 0)=f 0) (hπ:conj (f Real.pi)=f Real.pi)
    (hd:∀ θ∈K, HasDerivWithinAt f (d θ) K θ) {θ:ℝ} (hθ:θ∈Ioo (0:ℝ) τ) :
    HasDerivWithinAt (fun z:ℝ=>markedReflectBundle f (z:Ang))
      (markedReflectAngularJet d (θ:Ang)) (Ioi θ) θ := by
  let affine (c z:ℝ):ℂ:=f c+(z-c) • d c
  let p (z:ℝ):ℂ:=if z<0 then affine 0 z else if Real.pi<z then affine Real.pi z else f z
  have affineD (c:ℝ):HasDerivAt (affine c) (d c) c := by
    simpa only [affine,one_smul] using
      ((((hasDerivAt_id' c).sub_const c).smul_const (d c)).const_add (f c))
  have same (z:ℝ) (hz:z∈K):p z=f z := by
    simp only [p,ite_eq_right (not_lt.mpr hz.1),ite_eq_right (not_lt.mpr hz.2)]
  have K0 : (0:ℝ)∈K:=⟨le_rfl,Real.pi_pos.le⟩
  have Kπ : Real.pi∈K:=⟨Real.pi_pos.le,le_rfl⟩
  have H (z:ℝ) (hz:z∈K):HasDerivWithinAt p (d z) K z := (hd z hz).congr_of_mem same hz
  have full (z:ℝ) (hz:z∈K):HasDerivAt p (d z) z := by
    rcases eq_or_lt_of_le hz.1 with h0|h0
    · subst z
      have left : HasDerivWithinAt p (d 0) (Iic 0) 0 := by
        apply (affineD 0).hasDerivWithinAt.congr_of_mem _ (le_rfl : (0:ℝ)≤0)
        intro v hv
        rcases eq_or_lt_of_le hv with hv|hv
        · subst v; rw [same _ K0]; simp [affine]
        · simp only [p,ite_eq_left hv]
      have h:=left.union (H 0 K0)
      rw [Iic_union_Icc_eq_Iic Real.pi_pos.le] at h
      exact h.hasDerivAt (Iic_mem_nhds Real.pi_pos)
    · rcases eq_or_lt_of_le hz.2 with he|he
      · subst z
        have right : HasDerivWithinAt p (d Real.pi) (Ici Real.pi) Real.pi := by
          apply (affineD Real.pi).hasDerivWithinAt.congr_of_mem _ (le_rfl : Real.pi≤Real.pi)
          intro v hv
          rcases eq_or_lt_of_le hv with hv|hv
          · subst v; rw [same _ Kπ]; simp [affine]
          · simp only [p,ite_eq_right (not_lt.mpr (Real.pi_pos.le.trans hv.le)),ite_eq_left hv]
        have h:=(H Real.pi Kπ).union right
        rw [Icc_union_Ici_eq_Ici Real.pi_pos.le] at h
        exact h.hasDerivAt (Ici_mem_nhds Real.pi_pos)
      · exact (H z hz).hasDerivAt (Icc_mem_nhds h0 he)
  have ep : markedReflectCircleValue p=markedReflectCircleValue f := by
    funext t
    let z:=AddCircle.equivIco τ 0 t
    have hz : (z:ℝ)∈Ico (0:ℝ) τ := by simpa only [zero_add] using z.property
    change (if (z:ℝ)<Real.pi then p z else conj (p (τ-z))) =
      (if (z:ℝ)<Real.pi then f z else conj (f (τ-z)))
    by_cases h : (z:ℝ)<Real.pi
    · simpa only [ite_eq_left h] using same z ⟨hz.1,h.le⟩
    · rw [ite_eq_right h,ite_eq_right h,same _ ⟨by linarith [hz.2],by linarith [le_of_not_gt h]⟩]
  have bundle : markedReflectBundle p=markedReflectBundle f := by unfold markedReflectBundle; rw [ep]
  have hp₀ : conj (p 0)=p 0 := by rwa [same _ K0]
  have hpπ : conj (p Real.pi)=p Real.pi := by rwa [same _ Kπ]
  have h := markedAngular_reflected_right_angular_jet p d (hf.congr same) hp₀ hpπ full hθ
  rwa [bundle] at h

/-- All analytic data of one concrete core; no abstract core, angular
integrability, radial derivative in sup norm, or L² forcing is an input.
The total representatives outside the retained interval do not enter the
Fourier or physically measured estimates. The input field itself is never
set to zero at either radial end. -/
theorem markedAngular_exists_reflected_core {R a b:ℝ} (hL:2≤R/2)
    (hap:Icc (-R/2) (R/2) ⊆ Ioo a b)
    (u ux uθ:ℝ→ℝ→ℂ)
    (hu:ContinuousOn (Function.uncurry u) ((Ioo a b) ×ˢ K))
    (hux:ContinuousOn (Function.uncurry ux) ((Ioo a b) ×ˢ K))
    (huθ:ContinuousOn (Function.uncurry uθ) ((Ioo a b) ×ˢ K))
    (hdr:∀ x∈Ioo a b,∀ θ∈K,HasDerivAt (fun y=>u y θ) (ux x θ) x)
    (hdt:∀ x∈Icc (-R/2) (R/2),∀ θ∈K,HasDerivWithinAt (u x) (uθ x θ) K θ)
    (hreal:∀ x∈Ioo a b,conj (u x 0)=u x 0 ∧ conj (u x Real.pi)=u x Real.pi) :
    ∃ U:MarkedAngularRadialCore (R/2),
      U.h=(fun x=>markedReflectBundle (u x)) ∧ U.hx=(fun x=>markedReflectBundle (ux x)) ∧
      U.hθ=(fun x=>markedReflectAngularJet (uθ x)) ∧
      U.χ=markedAngularProofCutoff (R/2) ∧ U.dχ=markedAngularProofCutoffDeriv (R/2) ∧
      (∀ x∈Icc (-R/2) (R/2),|U.χ x|≤1 ∧ |U.dχ x|≤2 ∧ (|x|≤R/2-1→U.dχ x=0)) ∧
      (∀ x∈Icc (-R/2) (R/2),R/2-1/4≤|x|→U.χ x=0) := by
  let L:=R/2
  let I:=Icc (-R/2) (R/2)
  let A:ℝ→C(K,ℂ):=fun x=>ContinuousMap.mkD (Set.domRestrict K (uθ x)) 0
  let hx:ℝ→C(Ang,ℂ):=fun x=>markedReflectBundle (ux x)
  let T:C(Ang,ℂ)→L[ℂ]Lp ℂ 2 Pθ:=ContinuousMap.toLp 2 Pθ ℂ
  let V:ℝ→Lp ℂ 2 Pθ:=fun x=>T (hx x)+Complex.I • markedReflectAngularLp (A x)
  have hcA : ContinuousOn A I :=
    (ContinuousMap.continuousOn_mkD_restrict_of_uncurry (s:=Ioo a b) (t:=K) uθ (0:C(K,ℂ)) huθ).mono hap
  have hrad:=markedAngular_reflected_radial_sup_jet u ux hu hux hdr hreal
  have hcV:ContinuousOn V I :=
    (T.continuous.comp_continuousOn (hrad.1.mono hap)).add
      ((markedReflectAngularLp_nonexpanding.continuous.comp_continuousOn hcA).const_smul Complex.I)
  have hscale:=markedAngular_retained_two_ended_proof_cutoff hL
  have hcopy (x:ℝ) (hxI:x∈I) :
      markedReflectAngularRow (A x)=markedReflectAngularJet (uθ x) := by
    apply angularRow_read
    exact huθ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ=>⟨hap hxI,hθ⟩)
  have haev (x:ℝ) (hxI:x∈I) :
      (V x:Ang→ℂ) =ᵐ[Pθ] ((hx x:Ang→ℂ)+Complex.I • markedReflectAngularJet (uθ x)) := by
    have h1 : (T (hx x):Ang→ℂ)=ᵐ[Pθ](hx x:Ang→ℂ) :=
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) Pθ (hx x)
    have h2 := angularLp_coe (A x)
    rw [hcopy x hxI] at h2
    exact (Lp.coeFn_add _ _).trans
      (h1.add ((Lp.coeFn_smul Complex.I _).trans (h2.const_smul Complex.I)))
  have hi (x:ℝ) (hxI:x∈I) :
      IntervalIntegrable (fun θ:ℝ=>markedReflectAngularJet (uθ x) (θ:Ang)) volume 0 τ := by
    rw [←hcopy x hxI]
    exact angularRow_interval _ _ _
  have hi' (x:ℝ) (hxI:x∈I) : Integrable (markedReflectAngularJet (uθ x)) Pθ := by
    rw [←hcopy x hxI]
    exact memLp_one_iff_integrable.mp (markedReflectAngularRow_memLp _ 1)
  rcases hscale with ⟨_,hcd,hcd',hc0,hcneg,hcpos,hh,hplate,hext,_⟩
  let U:MarkedAngularRadialCore L:={
    h:=fun x=>markedReflectBundle (u x), hx:=hx, hθ:=fun x=>markedReflectAngularJet (uθ x)
    χ:=markedAngularProofCutoff L, dχ:=markedAngularProofCutoffDeriv L
    χ0:=hc0, χneg:=hcneg, χpos:=hcpos
    hr:=fun x h=>hrad.2 x (hap (by simpa only [neg_div] using h))
    hr':=by simpa only [neg_div] using hrad.1.mono hap
    hc:=fun x _=>hcd x, hc':=hcd'.continuousOn
    hd:=by
      intro x hxI θ hθ
      have hI : x∈I := by simpa only [I,L,neg_div] using hxI
      have hxt:=hreal x (hap hI)
      exact markedAngular_reflected_right_angular_jet_of_within (u x) (uθ x)
        (hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>⟨hap hI,hs⟩))
        hxt.1 hxt.2 (hdt x hI) hθ
    hi:=fun x h=>hi x (by simpa only [I,L,neg_div] using h)
    hi':=fun x h=>hi' x (by simpa only [I,L,neg_div] using h)
    H₂:=V
    H₂cont:=by simpa only [I,L,neg_div] using hcV
    H₂ae:=fun x h=>haev x (by simpa only [I,L,neg_div] using h)
  }
  exact ⟨U,rfl,rfl,rfl,rfl,rfl,fun x _=>⟨(hh x).1,(hh x).2,fun hxI=>(hplate x hxI).2⟩,
    fun x _ hxI=>(hext x hxI).1⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedReflectAngularRow_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedReflectAngularRow_memLp

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedReflectAngularLp_nonexpanding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedReflectAngularLp_nonexpanding

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_right_angular_jet_of_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_right_angular_jet_of_within

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_exists_reflected_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_exists_reflected_core
