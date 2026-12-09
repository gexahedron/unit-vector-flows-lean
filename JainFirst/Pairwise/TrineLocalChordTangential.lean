module

public import JainFirst.Pairwise.TrineLocalChordNormal
public import JainFirst.Pairwise.BalancedIntervalBarrier

/-! The cotangent coordinate of every actual model-contained chord vanishes
at small scale. Its second-order equation is derived from the native ODE. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

/-- The native balanced chord ODE yields the exact pendulum equation and,
by the interval barrier, a zero cotangent coordinate. -/
theorem nativeChord_lift_cotangent_zero
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (x : HamiltonianChord D globalTrine globalEquators)
    (other : Bool) (v : C(ChordInterval,ambientDomain))
    (hv : ∀ t, circleMap other (v t)=x.val t)
    (hU : ∀ t, ambientMap (v t) ∈ localModelTube)
    (hpair : ∀ t, v t ∈ pairDomain) :
    ∀ t, (v t).val.1.2=0 := by
  let f : ℝ → Space := fun t ↦ (v (chordParameter t)).val
  let q : ℝ → ℝ := fun t ↦ (f t).1.1
  let p : ℝ → ℝ := fun t ↦ (f t).1.2
  have hs : ContDiffOn ℝ ∞ f (Icc 0 1) :=
    (contMDiff_subtype_val.comp_contMDiffOn (nativeChord_lift_smooth x other v hv)).contDiffOn
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt q (ε*Real.cos (q t)*Real.sin (p t)) t ∧
      HasDerivAt p (-ε*Real.sin (q t)*Real.cos (p t)) t := by
    have hf := ((hs.mono Ioo_subset_Icc_self).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)
    have he := nativeChord_lift_equation ε hH x other v hv hU ht
    have h := hf.hasDerivAt
    change HasDerivAt f (deriv f t) t at h
    rw [show deriv f t=balancedVector ε (v (chordParameter t)).val from he] at h
    exact ⟨h.fst.fst,h.fst.snd⟩
  have hp2 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 p t :=
    ((hs.contDiffAt (Icc_mem_nhds ht.1 ht.2)).fst.snd).of_le (by simp)
  have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      deriv (deriv p) t + ε^2*(Real.sin (p t)*Real.cos (p t))=0 := by
    have he : deriv p =ᶠ[𝓝 t] fun r ↦ -ε*Real.sin (q r)*Real.cos (p r) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact (hd r hr).2.deriv
    have hder := (((hd t ht).1.sin.const_mul (-ε)).mul (hd t ht).2.cos).deriv
    change deriv (fun r ↦ -ε*Real.sin (q r)*Real.cos (p r)) t = _ at hder
    rw [he.deriv_eq,hder]
    have htrig := Real.sin_sq_add_cos_sq (q t)
    linear_combination -ε^2*Real.sin (p t)*Real.cos (p t)*htrig
  have hbot := (circleMap_trine_iff other (v chordStart) (hpair _)).mp
    (by rw [hv]; exact x.property.1)
  have htop := (circleMap_equators_iff other (v chordFinish)).mp
    (by rw [hv]; exact x.property.2.1)
  have hzero := JainFirst.Simplification12.balanced_interval_zero hs.fst.snd.continuousOn hp2
    (show p 0=0 from by simpa [p,f,chordParameter] using hbot.1)
    (show p 1=0 from by simpa [p,f,chordParameter] using htop.1)
    (sq_nonneg ε) hε heq
  intro t
  simpa only [p,q,f,chordParameter,projIcc_of_mem zero_le_one t.property] using hzero t t.property

/-- Every actual local chord at nonzero small scale is a constant critical
point on the circle. This includes all lifted coordinates, not only its ends. -/
theorem nativeChord_lift_constant_critical
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1) (hεne : ε≠0)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (x : HamiltonianChord D globalTrine globalEquators)
    (other : Bool) (v : C(ChordInterval,ambientDomain))
    (hv : ∀ t, circleMap other (v t)=x.val t)
    (hU : ∀ t, ambientMap (v t) ∈ localModelTube)
    (hpair : ∀ t, v t ∈ pairDomain) :
    ∃ q₀ : ℝ, Real.sin q₀=0 ∧ ∀ t, (v t).val=((q₀,0),((0,0),(0,0))) := by
  have hp := nativeChord_lift_cotangent_zero ε hε hH x other v hv hU hpair
  have hn := nativeChord_lift_normal_zero ε hH x other v hv hU hpair
  let f : ℝ → Space := fun t ↦ (v (chordParameter t)).val
  let q : ℝ → ℝ := fun t ↦ (f t).1.1
  have hs : ContDiffOn ℝ ∞ f (Icc 0 1) :=
    (contMDiff_subtype_val.comp_contMDiffOn (nativeChord_lift_smooth x other v hv)).contDiffOn
  have hdf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (balancedVector ε (f t)) t := by
    have hf := ((hs.mono Ioo_subset_Icc_self).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)
    have h := hf.hasDerivAt
    change HasDerivAt f (deriv f t) t at h
    rw [show deriv f t=balancedVector ε (f t) from
      nativeChord_lift_equation ε hH x other v hv hU ht] at h
    exact h
  have hdq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt q 0 t := by
    have h := (hdf t ht).fst.fst
    change HasDerivAt q (ε*Real.cos (q t)*Real.sin (v (chordParameter t)).val.1.2) t at h
    simpa only [hp,Real.sin_zero,mul_zero] using h
  have hm : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hqe : EqOn q (fun _ ↦ q (1/2)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hdq r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hdq r hr).deriv) ht hm
  have hqc : Continuous q :=
    ((continuous_subtype_val.comp (v.continuous.comp continuous_projIcc)).fst).fst
  have hqclosed := hqe.closure hqc continuous_const
  rw [closure_Ioo zero_ne_one] at hqclosed
  have hqall (t : ChordInterval) : (v t).val.1.1=q (1/2) := by
    simpa only [q,f,chordParameter,projIcc_of_mem zero_le_one t.property] using hqclosed t.property
  have hval (t : ChordInterval) : (v t).val=((q (1/2),0),((0,0),(0,0))) :=
    Prod.ext (Prod.ext (hqall t) (hp t)) (hn t)
  have hfconst : f=fun _ ↦ ((q (1/2),0),((0,0),(0,0))) := funext fun t ↦ hval _
  refine ⟨q (1/2),?_,hval⟩
  have he := (hdf (1/2) hm).deriv
  rw [hfconst,deriv_const] at he
  have he' := congrArg (fun z : Space ↦ z.1.2) he
  change 0= -ε*Real.sin (q (1/2))*Real.cos 0 at he'
  rw [Real.cos_zero,mul_one] at he'
  exact (mul_eq_zero.mp he'.symm).resolve_left (neg_ne_zero.mpr hεne)

end JainFirst.Pairwise.TrineAmbient
