module

public import JainFirst.Pairwise.TrineLocalStripEquation
public import Mathlib.Analysis.Calculus.MeanValue

/-! The normal coordinates of every model-contained native Hamiltonian chord
vanish. This uses only the actual chord equation and the two boundary planes;
no tangential chord classification or asymptotic estimate is required. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A continuous lift of an actual native chord is smooth up to both ends. -/
theorem nativeChord_lift_smooth
    {D : StripData trineProductForm} (x : HamiltonianChord D globalTrine globalEquators)
    (other : Bool) (v : C(ChordInterval,ambientDomain))
    (hv : ∀ t, circleMap other (v t)=x.val t) :
    ContMDiffOn 𝓘(ℝ) IS ∞ (v ∘ chordParameter) (Icc 0 1) := by
  have hc : Continuous (v ∘ chordParameter) :=
    v.continuous.comp (continuous_projIcc (a := 0) (b := 1) (h := zero_le_one))
  apply ContMDiffOn.of_comp_isLocalDiffeomorph (circleMap_localDiffeomorph other) hc.continuousOn
  simpa only [Function.comp_def,hv] using x.property.2.2.1

/-- The native Hamiltonian chord equation becomes the actual balanced ODE. -/
theorem nativeChord_lift_equation
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (x : HamiltonianChord D globalTrine globalEquators)
    (other : Bool) (v : C(ChordInterval,ambientDomain))
    (hv : ∀ t, circleMap other (v t)=x.val t)
    (hU : ∀ t, ambientMap (v t) ∈ localModelTube)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun s : ℝ ↦ (v (chordParameter s)).val) t =
      balancedVector ε (v (chordParameter t)).val := by
  have hs := nativeChord_lift_smooth x other v hv
  have hd := ((hs.mono Ioo_subset_Icc_self).mdifferentiableOn
    (by simp)).mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  have hc := mfderiv_comp_apply t ((contMDiff_circleMap other).mdifferentiableAt
    (by simp)) hd (1 : ℝ)
  have hm : circleMap other ∘ (v ∘ chordParameter)=x.val ∘ chordParameter :=
    funext fun s ↦ hv _
  rw [hm] at hc
  have he := x.property.2.2.2 t ht
  simp only [hH] at he
  have hfield := globalHamiltonian_circleMap_vectorField other ε (v (chordParameter t))
    (localModelTube_height (hU _))
  rw [hv] at hfield
  have hdv : mfderiv 𝓘(ℝ) IS (v ∘ chordParameter) t (1 : ℝ)=
      deriv (fun s : ℝ ↦ (v (chordParameter s)).val) t := by
    rw [← Manifold.mfderiv_subtype_val_comp_apply (f := v ∘ chordParameter),mfderiv_eq_fderiv]
    rfl
  apply circleMap_derivative_injective other (v (chordParameter t))
  exact (congrArg (mfderiv IS I₃ (circleMap other) (v (chordParameter t))) hdv.symm).trans
    (hc.symm.trans (he.trans hfield))

/-- Both boundary planes force all four constant normal coordinates to vanish.
No restriction on ε and no classification of the tangential chord is used. -/
theorem nativeChord_lift_normal_zero
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (x : HamiltonianChord D globalTrine globalEquators)
    (other : Bool) (v : C(ChordInterval,ambientDomain))
    (hv : ∀ t, circleMap other (v t)=x.val t)
    (hU : ∀ t, ambientMap (v t) ∈ localModelTube)
    (hpair : ∀ t, v t ∈ pairDomain) :
    ∀ t, (v t).val.2=((0,0),(0,0)) := by
  let f : ℝ → Space := fun s ↦ (v (chordParameter s)).val
  let n : ℝ → Plane × Plane := fun s ↦ (f s).2
  have hc : Continuous n := by
    exact (continuous_subtype_val.comp (v.continuous.comp continuous_projIcc)).snd
  have hs : ContDiffOn ℝ ∞ f (Icc 0 1) :=
    (contMDiff_subtype_val.comp_contMDiffOn (nativeChord_lift_smooth x other v hv)).contDiffOn
  have hn (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt n 0 s := by
    have hd := ((hs.mono Ioo_subset_Icc_self).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hs')
    have he := nativeChord_lift_equation ε hH x other v hv hU hs'
    have h := hd.hasDerivAt.snd
    change HasDerivAt n (deriv f s).2 s at h
    rw [show deriv f s=balancedVector ε (v (chordParameter s)).val from he] at h
    exact h
  have hm : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have he : EqOn n (fun _ ↦ n (1/2)) (Ioo (0 : ℝ) 1) := by
    intro s hs'
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hn r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hn r hr).deriv) hs' hm
  have hec := he.closure hc continuous_const
  rw [closure_Ioo (by norm_num : (0 : ℝ)≠1)] at hec
  have hbot := (circleMap_trine_iff other (v chordStart) (hpair _)).mp
    (by rw [hv]; exact x.property.1)
  have htop := (circleMap_equators_iff other (v chordFinish)).mp
    (by rw [hv]; exact x.property.2.1)
  have hn0 : n 0=(v chordStart).val.2 := by simp [n,f,chordParameter]
  have hn1 : n 1=(v chordFinish).val.2 := by simp [n,f,chordParameter]
  have h0 := hec (by constructor <;> norm_num : (0 : ℝ) ∈ Icc 0 1)
  have h1 := hec (by constructor <;> norm_num : (1 : ℝ) ∈ Icc 0 1)
  rw [hn0] at h0
  rw [hn1] at h1
  have hz : n (1/2)=((0,0),(0,0)) := by
    apply Prod.ext
    · apply Prod.ext
      · exact (congrArg (fun w : Plane × Plane ↦ w.1.1) h1).symm.trans htop.2.1
      · exact (congrArg (fun w : Plane × Plane ↦ w.1.2) h0).symm.trans hbot.2.1
    · apply Prod.ext
      · exact (congrArg (fun w : Plane × Plane ↦ w.2.1) h1).symm.trans htop.2.2
      · exact (congrArg (fun w : Plane × Plane ↦ w.2.2) h0).symm.trans hbot.2.2
  intro t
  have h := (hec t.property).trans hz
  simpa only [n,f,chordParameter,projIcc_of_mem zero_le_one t.property] using h

end JainFirst.Pairwise.TrineAmbient
