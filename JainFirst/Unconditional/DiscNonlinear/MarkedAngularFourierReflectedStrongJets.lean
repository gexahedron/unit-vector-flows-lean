module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! First literal strong reflected jet on the retained radial apron. No reflected
strong derivative is a hypothesis; the angular jet need not be continuous
at the reflecting ray. No geometric section, coercivity or end trace is supplied. -/

@[expose] public noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology Interval ComplexConjugate
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
local notation "τ" => (2 * Real.pi : ℝ)
local notation "Ang" => AddCircle τ
local notation "K" => Icc (0:ℝ) Real.pi
local instance : Fact (0 < τ) := ⟨by positivity⟩

/-- At pi the value is chosen on the reflected sector; equality to the
unreflected value follows from the real trace, not from either jet. -/
def markedReflectSectorValue (f:ℝ→ℂ) (θ:ℝ) : ℂ :=
  if θ<Real.pi then f θ else conj (f (τ-θ))

def markedReflectCircleValue (f:ℝ→ℂ) : Ang→ℂ :=
  AddCircle.liftIco τ 0 (markedReflectSectorValue f)

/-- Total bundle. The default is unreachable on every admitted radial slice,
including both retained ends, as proved below. -/
def markedReflectBundle (f:ℝ→ℂ) : C(Ang,ℂ) :=
  ContinuousMap.mkD (markedReflectCircleValue f) 0

def markedReflectAngularJet (g:ℝ→ℂ) : Ang→ℂ :=
  AddCircle.liftIco τ 0 (fun θ=>if θ<Real.pi then g θ else -conj (g (τ-θ)))

private theorem reflectBundle_cont {f:ℝ→ℂ} (hf:ContinuousOn f K)
    (h₀:conj (f 0)=f 0) (hπ:conj (f Real.pi)=f Real.pi) :
    Continuous (markedReflectCircleValue f) := by
  apply AddCircle.liftIco_zero_continuous
  · have hnot : ¬ τ<Real.pi := by linarith [Real.pi_pos]
    simp only [markedReflectSectorValue,ite_eq_left Real.pi_pos,ite_eq_right hnot,sub_self,h₀]
  · have hsub : MapsTo (fun θ:ℝ=>τ-θ) (Icc Real.pi τ) K := by
      intro θ hθ
      exact ⟨sub_nonneg.mpr hθ.2,by linarith [hθ.1]⟩
    have low : ContinuousOn (markedReflectSectorValue f) K := by
      apply hf.congr
      intro θ hθ
      by_cases h : θ<Real.pi
      · exact ite_eq_left h
      · have : θ=Real.pi := le_antisymm hθ.2 (le_of_not_gt h)
        subst θ
        simpa only [markedReflectSectorValue,lt_irrefl,ite_false, show τ-Real.pi=Real.pi by ring] using hπ
    have high : ContinuousOn (markedReflectSectorValue f) (Icc Real.pi τ) := by
      apply (Complex.continuous_conj.comp_continuousOn
        (hf.comp (continuous_const.sub continuous_id).continuousOn hsub)).congr
      intro θ hθ
      exact ite_eq_right (not_lt.mpr hθ.1)
    rw [← Icc_union_Icc_eq_Icc Real.pi_pos.le (by linarith [Real.pi_pos] : Real.pi≤τ)]
    exact low.union_of_isClosed high isClosed_Icc isClosed_Icc

private theorem reflectBundle_eval {f:ℝ→ℂ} (hf:ContinuousOn f K)
    (h₀:conj (f 0)=f 0) (hπ:conj (f Real.pi)=f Real.pi)
    {θ:ℝ} (hθ:θ∈Ico (0:ℝ) τ) :
    markedReflectBundle f (θ:Ang) = markedReflectSectorValue f θ := by
  rw [markedReflectBundle,ContinuousMap.mkD_apply_of_continuous (reflectBundle_cont hf h₀ hπ)]
  exact AddCircle.liftIco_zero_coe_apply hθ

private theorem reflectBundle_dist {f g:ℝ→ℂ} (hf:ContinuousOn f K) (hg:ContinuousOn g K)
    (f₀:conj (f 0)=f 0) (fπ:conj (f Real.pi)=f Real.pi)
    (g₀:conj (g 0)=g 0) (gπ:conj (g Real.pi)=g Real.pi) :
    dist (markedReflectBundle f) (markedReflectBundle g) ≤
      dist (ContinuousMap.mkD (Set.domRestrict K f) (0:C(K,ℂ)))
        (ContinuousMap.mkD (Set.domRestrict K g) (0:C(K,ℂ))) := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  let z:=AddCircle.equivIco τ 0 t
  have hz : (z:ℝ)∈Ico (0:ℝ) τ := by simpa only [zero_add] using z.property
  have ht : ((z:ℝ):Ang)=t := AddCircle.coe_equivIco
  rw [←ht,reflectBundle_eval hf f₀ fπ hz,reflectBundle_eval hg g₀ gπ hz]
  have dom (w:K) : dist (f w) (g w) ≤
      dist (ContinuousMap.mkD (Set.domRestrict K f) (0:C(K,ℂ)))
        (ContinuousMap.mkD (Set.domRestrict K g) (0:C(K,ℂ))) := by
    simpa only [ContinuousMap.mkD_apply_of_continuousOn hf,
      ContinuousMap.mkD_apply_of_continuousOn hg] using
      (ContinuousMap.dist_apply_le_dist (f:=ContinuousMap.mkD (Set.domRestrict K f) (0:C(K,ℂ)))
        (g:=ContinuousMap.mkD (Set.domRestrict K g) (0:C(K,ℂ))) w)
  by_cases h : (z:ℝ)<Real.pi
  · simpa only [markedReflectSectorValue,ite_eq_left h] using dom ⟨z,hz.1,h.le⟩
  · rw [markedReflectSectorValue,markedReflectSectorValue,ite_eq_right h,ite_eq_right h,Complex.dist_conj_conj]
    exact dom ⟨τ-(z:ℝ),by linarith [hz.2],by linarith [le_of_not_gt h]⟩

private theorem sectorSlice_cont {a b:ℝ} {u:ℝ→ℝ→ℂ}
    (hu:ContinuousOn (Function.uncurry u) ((Ioo a b) ×ˢ K))
    {x:ℝ} (hx:x∈Ioo a b) : ContinuousOn (u x) K := by
  exact hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ=>⟨hx,hθ⟩)

private theorem reflectBundle_contOn {a b:ℝ} {u:ℝ→ℝ→ℂ}
    (hu:ContinuousOn (Function.uncurry u) ((Ioo a b) ×ˢ K))
    (hr:∀ x∈Ioo a b,conj (u x 0)=u x 0 ∧ conj (u x Real.pi)=u x Real.pi) :
    ContinuousOn (fun x=>markedReflectBundle (u x)) (Ioo a b) := by
  let A : ℝ → C(K,ℂ) := fun x=>ContinuousMap.mkD (Set.domRestrict K (u x)) 0
  let B : ℝ → C(Ang,ℂ) := fun x=>markedReflectBundle (u x)
  have hc : ContinuousOn A (Ioo a b) :=
    ContinuousMap.continuousOn_mkD_restrict_of_uncurry (s:=Ioo a b) (t:=K) u (0:C(K,ℂ)) hu
  have cmp (y x:ℝ) (hy:y∈Ioo a b) (hx:x∈Ioo a b) : dist (B y) (B x)≤dist (A y) (A x) :=
    reflectBundle_dist (f:=u y) (g:=u x) (sectorSlice_cont (u:=u) hu hy) (sectorSlice_cont (u:=u) hu hx)
      (hr y hy).1 (hr y hy).2 (hr x hx).1 (hr x hx).2
  change ContinuousOn B (Ioo a b)
  apply (Metric.continuousOn_iff (f:=B) (s:=Ioo a b)).mpr
  intro x hx ε hε
  obtain ⟨δ,hδ,he⟩:=(Metric.continuousOn_iff (f:=A) (s:=Ioo a b)).mp hc x hx ε hε
  exact ⟨δ,hδ,fun y hy hyx=>(cmp y x hy hx).trans_lt (he y hy hyx)⟩

/-- The primal field and its jointly continuous radial partial are supplied on
the actual half rectangle. Endpoint reality of the radial partial is derived
from that of the field along the apron. The result is a strong derivative
in the compact circle's uniform norm, even at the retained radial ends. -/
theorem markedAngular_reflected_radial_sup_jet {a b:ℝ} (u ux:ℝ→ℝ→ℂ)
    (hu:ContinuousOn (Function.uncurry u) ((Ioo a b) ×ˢ K))
    (hd:ContinuousOn (Function.uncurry ux) ((Ioo a b) ×ˢ K))
    (hder:∀ x∈Ioo a b,∀ θ∈K,HasDerivAt (fun y=>u y θ) (ux x θ) x)
    (hreal:∀ x∈Ioo a b,conj (u x 0)=u x 0 ∧ conj (u x Real.pi)=u x Real.pi) :
    ContinuousOn (fun x=>markedReflectBundle (ux x)) (Ioo a b) ∧
    ∀ x∈Ioo a b, HasDerivAt (fun y=>markedReflectBundle (u y)) (markedReflectBundle (ux x)) x := by
  let cj:ℂ→L[ℝ]ℂ:=Complex.conjCLE.toContinuousLinearMap
  have realD (x:ℝ) (hx:x∈Ioo a b) (θ:ℝ) (hθ:θ∈K)
      (hτ:∀ y∈Ioo a b,conj (u y θ)=u y θ) : conj (ux x θ)=ux x θ := by
    have dc : HasDerivAt (fun y=>conj (u y θ)) (conj (ux x θ)) x :=
      cj.hasFDerivAt.comp_hasDerivAt x (hder x hx θ hθ)
    apply (dc.congr_of_eventuallyEq _).unique (hder x hx θ hθ)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hτ y hy).symm
  have hr' (x:ℝ) (hx:x∈Ioo a b) :
      conj (ux x 0)=ux x 0 ∧ conj (ux x Real.pi)=ux x Real.pi :=
    ⟨realD x hx 0 ⟨le_rfl,Real.pi_pos.le⟩ (fun y hy=>(hreal y hy).1),
     realD x hx Real.pi ⟨Real.pi_pos.le,le_rfl⟩ (fun y hy=>(hreal y hy).2)⟩
  let H:=fun x=>markedReflectBundle (u x)
  let V:=fun x=>markedReflectBundle (ux x)
  have hc : ContinuousOn V (Ioo a b) := reflectBundle_contOn hd hr'
  refine ⟨hc,?_⟩
  have point (x:ℝ) (hx:x∈Ioo a b) (t:Ang) : HasDerivAt (fun y=>H y t) (V x t) x := by
    let z:=AddCircle.equivIco τ 0 t
    have hz : (z:ℝ)∈Ico (0:ℝ) τ := by simpa only [zero_add] using z.property
    have ht : ((z:ℝ):Ang)=t := AddCircle.coe_equivIco
    have e (y:ℝ) (hy:y∈Ioo a b) : H y t=markedReflectSectorValue (u y) z := by
      rw [←ht]; exact reflectBundle_eval (sectorSlice_cont hu hy) (hreal y hy).1 (hreal y hy).2 hz
    have ed : V x t=markedReflectSectorValue (ux x) z := by
      rw [←ht]; exact reflectBundle_eval (sectorSlice_cont hd hx) (hr' x hx).1 (hr' x hx).2 hz
    rw [ed]
    by_cases hzπ:(z:ℝ)<Real.pi
    · rw [markedReflectSectorValue,ite_eq_left hzπ]
      apply (hder x hx z ⟨hz.1,hzπ.le⟩).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (e y hy).trans (ite_eq_left hzπ)
    · rw [markedReflectSectorValue,ite_eq_right hzπ]
      have hd':HasDerivAt (fun y=>conj (u y (τ-(z:ℝ)))) (conj (ux x (τ-(z:ℝ)))) x :=
        cj.hasFDerivAt.comp_hasDerivAt x
          (hder x hx _ ⟨by linarith [hz.2],by linarith [le_of_not_gt hzπ]⟩)
      apply hd'.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (e y hy).trans (ite_eq_right hzπ)
  intro x hx
  have q:HasDerivAt (fun y=>∫ r in x..y,V r) (V x) x :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) ((hc x hx).continuousAt (isOpen_Ioo.mem_nhds hx))
  apply (q.const_add (H x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  ext t
  have hsub : uIcc x y ⊆ Ioo a b := Set.ordConnected_Ioo.uIcc_subset hx hy
  have hv : IntervalIntegrable V volume x y := (hc.mono hsub).intervalIntegrable
  let ev:C(Ang,ℂ)→L[ℝ]ℂ:=ContinuousMap.evalCLM ℝ t
  have hv':IntervalIntegrable (fun r=>V r t) volume x y :=
    (ev.continuous.comp_continuousOn (hc.mono hsub)).intervalIntegrable
  have he:(∫ r in x..y,V r) t=∫ r in x..y,V r t := (ev.intervalIntegral_comp_comm hv).symm
  have hft:= intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr=>point r (hsub hr) t) hv'
  change H y t=H x t+(∫ r in x..y,V r) t
  rw [he,hft]
  abel

/-- At pi this is specifically the right jet from the conjugate branch.
No artificial matching of the two angular derivatives is required. -/
theorem markedAngular_reflected_right_angular_jet (f d:ℝ→ℂ) (hf:ContinuousOn f K)
    (h₀:conj (f 0)=f 0) (hπ:conj (f Real.pi)=f Real.pi)
    (hd:∀ θ∈K, HasDerivAt f (d θ) θ) {θ:ℝ} (hθ:θ∈Ioo (0:ℝ) τ) :
    HasDerivWithinAt (fun z:ℝ=>markedReflectBundle f (z:Ang))
      (markedReflectAngularJet d (θ:Ang)) (Ioi θ) θ := by
  have hjet : markedReflectAngularJet d (θ:Ang) =
      (if θ<Real.pi then d θ else -conj (d (τ-θ))) :=
    AddCircle.liftIco_zero_coe_apply ⟨hθ.1.le,hθ.2⟩
  rw [hjet]
  have hw : Ioo (0:ℝ) τ ∈ 𝓝[Ioi θ] θ := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hθ)
  by_cases h : θ<Real.pi
  · rw [ite_eq_left h]
    apply (hd θ ⟨hθ.1.le,h.le⟩).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hw,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with z hz hzπ
      exact (reflectBundle_eval hf h₀ hπ ⟨hz.1.le,hz.2⟩).trans (ite_eq_left hzπ)
    · exact (reflectBundle_eval hf h₀ hπ ⟨hθ.1.le,hθ.2⟩).trans (ite_eq_left h)
  · rw [ite_eq_right h]
    have hs : HasDerivAt (fun z:ℝ=>τ-z) (-1) θ := by
      simpa only [sub_eq_add_neg] using ((hasDerivAt_id' θ).fun_neg.const_add τ)
    have hback : HasDerivAt (fun z:ℝ=>f (τ-z)) (-(d (τ-θ))) θ := by
      apply ((hd (τ-θ) ⟨by linarith [hθ.2],by linarith [le_of_not_gt h]⟩).scomp θ hs).congr_deriv
      simp
    let cj:ℂ→L[ℝ]ℂ:=Complex.conjCLE.toContinuousLinearMap
    have hcon : HasDerivAt (fun z:ℝ=>conj (f (τ-z))) (-conj (d (τ-θ))) θ := by
      change HasDerivAt (fun z:ℝ=>cj (f (τ-z))) (-(cj (d (τ-θ)))) θ
      exact (cj.hasFDerivAt.comp_hasDerivAt θ hback).congr_deriv (cj.map_neg _)
    apply hcon.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hw,self_mem_nhdsWithin] with z hz hzθ
      have hzπ : ¬ z<Real.pi := not_lt.mpr ((le_of_not_gt h).trans (le_of_lt hzθ))
      exact (reflectBundle_eval hf h₀ hπ ⟨hz.1.le,hz.2⟩).trans (ite_eq_right hzπ)
    · exact (reflectBundle_eval hf h₀ hπ ⟨hθ.1.le,hθ.2⟩).trans (ite_eq_right h)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_radial_sup_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_radial_sup_jet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_right_angular_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_reflected_right_angular_jet
