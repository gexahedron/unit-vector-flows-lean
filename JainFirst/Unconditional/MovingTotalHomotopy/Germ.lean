module
public import JainFirst.Unconditional.MovingTotalHomotopy.Augmented

public import JainFirst.Unconditional.MovingEndInverse.LocalIsolation
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Topology.ProperRay
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! Recover the unique nearby native solution at every small time on the same perturbation slice. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology TopologicalSpace
open scoped ContDiff Topology

namespace JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

open JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X P Y Z M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
  {time : Z → ℝ} {param : Z → P} {readout : Z → M}
  {F : X × (ℝ × P) → Y} {R : X × (ℝ × P) → M} {N : Set (X × (ℝ × P))}
  (C : OriginalZeroChart time param readout F R N)



variable [CompleteSpace X] [CompleteSpace Y]


def TimeGerm (τ : Z → ℝ) (z : Z) : Prop :=
  ∃ γ : ℝ → Z, γ 0 = z ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt γ t ∧ τ (γ t) = t) ∧
    ∀ᶠ y in 𝓝 z, γ (τ y) = y

theorem native_time_germ (c : P) (hN : (0,(0,c)) ∈ N) (hz : F (0,(0,c)) = 0)
    (hs : ContDiffOn ℝ ∞ F N) {D : X →L[ℝ] Y}
    (hD : HasFDerivAt (fun x ↦ F (x,(0,c))) D 0) (hb : Bijective D) :
    TimeGerm (fun z : NativeAt param c ↦ time z.val)
      (C.restrictChart c ⟨⟨(0,0),hz⟩,hN⟩).val := by
  classical
  let f := fixedEquation F c
  have hi : ContDiff ℝ ∞ (fixedInclusion (X := X) c) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hf : ContDiffAt ℝ ∞ f (0,0) :=
    (hs.contDiffAt (C.sourceDomain_open.mem_nhds
      (show fixedInclusion c ((0,0) : X × ℝ) ∈ N from hN))).comp (0,0) hi.contDiffAt
  obtain ⟨L,hL,hg⟩ := augmented_inverse hf hD hb
  have h0 : L (0,0) = (0,0) := (hg _).trans (Prod.ext hz rfl)
  let a (t : ℝ) := L.symm (0,t)
  have ha0 : a 0 = (0,0) := by change L.symm (0,0) = _; rw [← h0,L.left_inv hL]
  have hc : Continuous (fun t : ℝ ↦ ((0 : Y),t)) := continuous_const.prodMk continuous_id
  have hmem : (0,0) ∈ L.target := h0 ▸ L.map_source hL
  have ha : ContinuousAt a 0 := (L.continuousAt_symm hmem).comp hc.continuousAt
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), (0,t) ∈ L.target ∧ fixedInclusion c (a t) ∈ N := by
    refine (hc.continuousAt.eventually (L.open_target.mem_nhds hmem)).and ?_
    apply (hi.continuous.continuousAt.comp ha).eventually
    exact C.sourceDomain_open.mem_nhds (by simpa only [Function.comp_apply,ha0,fixedInclusion] using hN)
  let V := restrictedDomain F N c
  let x : V := ⟨⟨(0,0),hz⟩,hN⟩
  let b (t : ℝ) : V :=
    if h : (0,t) ∈ L.target ∧ fixedInclusion c (a t) ∈ N then
      ⟨⟨a t,congrArg Prod.fst ((hg _).symm.trans (L.right_inv h.1))⟩,h.2⟩
    else x
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), (b t).val.val = a t := by
    filter_upwards [he] with t ht
    simp only [b,dite_eq_left ht]
  let p (v : V) := (C.restrictChart c v).val
  have hp : IsOpenEmbedding p := C.restrictedEmbedding c
  have htime (v : V) : time (p v).val = v.val.val.2 := C.time_readout (liftAt v)
  refine ⟨p ∘ b,congrArg p (Subtype.ext (Subtype.ext (heq.self_of_nhds.trans ha0))),?_,?_⟩
  · filter_upwards [he,heq.eventually_nhds] with t ht het
    have hg' : ContinuousAt b t := by
      have hb : ContinuousAt (fun u ↦ (b u).val.val) t :=
        (show ContinuousAt a t from (L.continuousAt_symm ht.1).comp hc.continuousAt).congr
          (show (fun u ↦ (b u).val.val) =ᶠ[𝓝 t] a from het).symm
      have hb' : ContinuousAt (fun u ↦ (b u).val) t :=
        hb.codRestrict (t := {x : X × ℝ | F (fixedInclusion c x) = 0}) (fun u ↦ (b u).val.property)
      exact hb'.codRestrict (t := {v : restrictedZeros F c | fixedInclusion c v.val ∈ N}) (fun u ↦ (b u).property)
    refine ⟨hp.continuous.continuousAt.comp hg',?_⟩
    change time (p (b t)).val = t
    rw [htime,het.self_of_nhds]
    exact congrArg Prod.snd ((hg _).symm.trans (L.right_inv ht.1))
  have hv : ContinuousAt (fun v : V ↦ v.val.val) x :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hy : ∀ᶠ v in 𝓝 x, b v.val.val.2 = v := by
    filter_upwards [hv.snd.eventually heq,hv.eventually (L.open_source.mem_nhds hL)] with v htv hmv
    apply Subtype.ext
    apply Subtype.ext
    have hv' : (0,v.val.val.2) = L v.val.val := by
      rw [hg]
      exact Prod.ext v.val.property.symm rfl
    change (b v.val.val.2).val.val = a v.val.val.2 at htv
    rw [htv]
    exact (congrArg L.symm hv').trans (L.left_inv hmv)
  filter_upwards [hp.isOpenMap.image_mem_nhds hy] with y hy'
  obtain ⟨v,hv',rfl⟩ := hy'
  change p (b (time (p v).val)) = p v
  rw [htime,show b v.val.val.2 = v from hv']

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
