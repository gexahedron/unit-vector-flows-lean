module

public import JainFirst.NativeInterface.V2.AffineCornerReparametrization
public import JainFirst.NativeInterface.V2.AffineAtlasCornerOverlap
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineAtlasCornerOverlap
import all JainFirst.NativeInterface.V2.AffineCornerTransitionHomeomorph
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The underlying positive graph is read by the existing atlas transition.
For reparametrized patches its value is the conjugate of the raw affine
transition through the two exact signed coordinate charts.
-/

open Filter Function Set Topology
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.AffineChartPair

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (C : AffineChartPair O)
  (F : SignedSewingReparametrization C.source.edges C.source.bodyCount)
  (G : SignedSewingReparametrization C.target.edges C.target.bodyCount)
  {m m' : ℕ}
  (A : SewingPatch O C.source.edges C.source.bodyCount C.source.sewnArity m)
  (B : SewingPatch O C.target.edges C.target.bodyCount C.target.sewnArity m')

variable (hA : ∀ p, SewingPositive p → A.parentDomain p =
  (C.source.affineNormalizedBodyParent C.source_valid (F.chart p)).val)
  (hB : ∀ q, SewingPositive q → B.parentDomain q =
    (C.target.affineNormalizedBodyParent C.target_valid (G.chart q)).val)

include hA hB in
private theorem reparam_parent_eq (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : SewingPositive p) (hq : SewingPositive q) (he : HEq (A.parentDomain p) (B.parentDomain q)) :
    C.parentAtTargetArity (F.chart p) =
      (C.target.affineNormalizedBodyParent C.target_valid (G.chart q)).val :=
  cast_of_heq C.arity_eq ((heq_of_eq (hA p hp)).symm.trans (he.trans (heq_of_eq (hB q hq))))

include hA hB in
private theorem reparam_extTransition_eq_on_graph
    (p : C.SourceParameter) (hp : ∀ e, 0 ≤ p.1 e)
    (q : C.TargetParameter) (hq : ∀ e, 0 ≤ q.1 e) (h : SharesPositiveLimit A B p q) :
    affineLimitTransition A B p = C.reparamTransition F G p := by
  have hEx : ∃ y, (∀ e, 0 ≤ y.1 e) ∧ SharesPositiveLimit A B p y := ⟨q,hq,h⟩
  unfold affineLimitTransition
  rw [dite_eq_left hEx]
  obtain ⟨ps,qs,hS,hP,hQ⟩ := hEx.choose_spec.2
  exact (C.reparamCornerOverlap_of_shared_limit F G p hEx.choose hp hEx.choose_spec.1 ps qs
    (fun k ↦ (hS k).1) (fun k ↦ (hS k).2.1)
    (fun k ↦ C.reparam_parent_eq F G A B hA hB (ps k) (qs k) (hS k).1 (hS k).2.1 (hS k).2.2)
    hP hQ).1.symm

include hA hB in
private theorem reparam_extTransition_eq_on_overlap
    (p : C.SourceParameter) (hp : p ∈ C.reparamOverlap F G) :
    affineLimitTransition A B p = C.reparamTransition F G p := by
  obtain ⟨ps,qs,hS,hP,hQ⟩ := C.reparamOverlap_approached_by_positive_pairs F G p hp
  have hG : SharesPositiveLimit A B p (C.reparamTransition F G p) := by
    refine ⟨ps,qs,fun k ↦ ⟨(hS k).1,(hS k).2.1,?_⟩,hP,hQ⟩
    exact (heq_of_eq (hA (ps k) (hS k).1)).trans
      ((heq_of_cast C.arity_eq (hS k).2.2).trans (heq_of_eq (hB (qs k) (hS k).2.1)).symm)
  have hNonneg := C.symm.reparamOverlap_nonnegative G F
    ((C.reparamTransition_maps_and_inverse F G p hp).1)
  exact C.reparam_extTransition_eq_on_graph F G A B hA hB p
    (C.reparamOverlap_nonnegative F G hp) (C.reparamTransition F G p) hNonneg hG

include hA hB in
/-- On its actual overlap, the transported parameter value is the inverse
target coordinate of the same raw atlas transition. -/
private theorem reparam_extTransition_eq_conjugate
    (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter) (hp : p ∈ C.reparamOverlap F G) :
    affineLimitTransition A B p = G.chart.symm (affineLimitTransition
      (C.source.affineNormalizedBodySewingPatch C.source_valid v)
      (C.target.affineNormalizedBodySewingPatch C.target_valid w) (F.chart p)) := by
  rw [C.extTransition_eq_on_sourceOverlap v w (F.chart p) hp.1]
  exact C.reparam_extTransition_eq_on_overlap F G A B hA hB p hp

include hA hB in
private theorem reparam_extTransition_eq_of_positive
    (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : SewingPositive p) (hq : SewingPositive q) (he : HEq (A.parentDomain p) (B.parentDomain q)) :
    affineLimitTransition A B p = q := by
  have hG : SharesPositiveLimit A B p q :=
    ⟨fun _ ↦ p,fun _ ↦ q,fun _ ↦ ⟨hp,hq,he⟩,tendsto_const_nhds,tendsto_const_nhds⟩
  exact (C.reparam_extTransition_eq_on_graph F G A B hA hB p (fun e ↦ (hp e).le)
    q (fun e ↦ (hq e).le) hG).trans
    (C.reparamTransition_eq_of_parent_eq F G p q hp hq (C.reparam_parent_eq F G A B hA hB p q hp hq he))

include hA hB in
set_option maxHeartbeats 1800000 in
private theorem reparam_extTransition_overlap
    (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e) (h : SharesPositiveLimit A B p q) :
    affineLimitTransition A B p = q ∧
    ∃ (U : Set C.SourceParameter) (V : Set C.TargetParameter),
      p ∈ U ∧ q ∈ V ∧
      U ⊆ {x | ∀ e, 0 ≤ x.1 e} ∧ V ⊆ {x | ∀ e, 0 ≤ x.1 e} ∧
      IsOpen {x : {x : C.SourceParameter | ∀ e, 0 ≤ x.1 e} | x.val ∈ U} ∧
      IsOpen {x : {x : C.TargetParameter | ∀ e, 0 ≤ x.1 e} | x.val ∈ V} ∧
      ContDiffOn ℝ ∞ (affineLimitTransition A B) U ∧
      ContDiffOn ℝ ∞ (affineLimitTransition B A) V ∧
      ∃ e : U ≃ₜ V, (∀ x, (e x).val = affineLimitTransition A B x.val) ∧
        (∀ x, (e.symm x).val = affineLimitTransition B A x.val) := by
  obtain ⟨ps,qs,hS,hP,hQ⟩ := h
  obtain ⟨hEq,_,hU,hV⟩ := C.reparamCornerOverlap_of_shared_limit F G p q hp hq ps qs
    (fun k ↦ (hS k).1) (fun k ↦ (hS k).2.1)
    (fun k ↦ C.reparam_parent_eq F G A B hA hB (ps k) (qs k) (hS k).1 (hS k).2.1 (hS k).2.2)
    hP hQ
  have hF := C.reparam_extTransition_eq_on_overlap F G A B hA hB
  have hG := C.symm.reparam_extTransition_eq_on_overlap G F B A hB hA
  refine ⟨(hF p hU).trans hEq,C.reparamOverlap F G,C.symm.reparamOverlap G F,hU,hV,
    C.reparamOverlap_nonnegative F G,C.symm.reparamOverlap_nonnegative G F,
    C.reparamOverlap_relOpen F G,C.symm.reparamOverlap_relOpen G F,
    (C.contDiffOn_reparamTransition F G).congr hF,(C.symm.contDiffOn_reparamTransition G F).congr hG,
    C.reparamOverlapHomeomorph F G,fun x ↦ (hF x.val x.property).symm,fun x ↦ (hG x.val x.property).symm⟩

end JainFirst.NativeInterface.V2.AffineChartPair

