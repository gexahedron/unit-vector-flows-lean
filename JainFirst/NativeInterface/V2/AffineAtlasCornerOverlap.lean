module

public import JainFirst.NativeInterface.V2.AffineCornerTransitionHomeomorph
public import JainFirst.NativeInterface.V2.AffineNormalizedPatchOverlap
import all JainFirst.NativeInterface.V2.AffineCornerTransitionHomeomorph
import all JainFirst.NativeInterface.V2.AffineCornerTransitionLimits
import all JainFirst.NativeInterface.V2.AffineCornerReadback
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedPatchOverlap
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The same affine atlas has a single transition on its positive overlaps
and at joint corner limits. The closed positive graph selects its value,
independently of any particular presentation of a patch by a tree.
-/

open Filter Function Set Topology
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def SharesPositiveLimit {q b q' b' n n' m m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (p : SewingParameters q b) (p' : SewingParameters q' b') : Prop :=
  ∃ ps : ℕ → SewingParameters q b, ∃ qs : ℕ → SewingParameters q' b',
    (∀ k, SewingPositive (ps k) ∧ SewingPositive (qs k) ∧
      HEq (A.parentDomain (ps k)) (B.parentDomain (qs k))) ∧
    Tendsto ps atTop (𝓝 p) ∧ Tendsto qs atTop (𝓝 p')

private def affineLimitTransition {q b q' b' n n' m m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (p : SewingParameters q b) : SewingParameters q' b' := by
  classical
  exact if h : ∃ y, (∀ e, 0 ≤ y.1 e) ∧ SharesPositiveLimit A B p y
    then h.choose else (fun _ ↦ 0,fun _ ↦ 0)

/-- The atlas transition extending its positive graph across all
shared nonnegative parameter limits. -/
def affineNormalizedBodyCornerTransition (O : Type) (q b n m : ℕ)
    (A B : SewingPatch O q b n m) : SewingParameters q b → SewingParameters q b :=
  affineLimitTransition A B

private theorem cast_of_heq {n n' : ℕ} (h : n = n') {d : Domain n} {d' : Domain n'}
    (hd : HEq d d') : (show Domain n' from h ▸ d) = d' := by
  subst n'
  exact eq_of_heq hd

private theorem heq_of_cast {n n' : ℕ} (h : n = n') {d : Domain n} {d' : Domain n'}
    (hd : (show Domain n' from h ▸ d) = d') : HEq d d' := by
  subst n'
  exact heq_of_eq hd

namespace AffineChartPair

private theorem extTransition_eq_on_graph (C : AffineChartPair O)
    (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter) (hp : ∀ e, 0 ≤ p.1 e)
    (q : C.TargetParameter) (hq : ∀ e, 0 ≤ q.1 e)
    (h : SharesPositiveLimit (C.source.affineNormalizedBodySewingPatch C.source_valid v)
      (C.target.affineNormalizedBodySewingPatch C.target_valid w) p q) :
    affineLimitTransition (C.source.affineNormalizedBodySewingPatch C.source_valid v)
      (C.target.affineNormalizedBodySewingPatch C.target_valid w) p = C.transition p := by
  have hEx : ∃ y, (∀ e, 0 ≤ y.1 e) ∧
      SharesPositiveLimit (C.source.affineNormalizedBodySewingPatch C.source_valid v)
        (C.target.affineNormalizedBodySewingPatch C.target_valid w) p y := ⟨q,hq,h⟩
  unfold affineLimitTransition
  rw [dite_eq_left hEx]
  obtain ⟨ps,qs,hSeq,hP,hQ⟩ := hEx.choose_spec.2
  exact (C.transition_eq_of_shared_limit p hEx.choose hp hEx.choose_spec.1 ps qs
    (fun k ↦ (hSeq k).1) (fun k ↦ (hSeq k).2.1) (fun k ↦ cast_of_heq C.arity_eq (hSeq k).2.2)
    hP hQ).symm

private theorem extTransition_eq_on_sourceOverlap (C : AffineChartPair O)
    (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter) (hp : p ∈ C.sourceOverlap) :
    affineLimitTransition (C.source.affineNormalizedBodySewingPatch C.source_valid v)
      (C.target.affineNormalizedBodySewingPatch C.target_valid w) p = C.transition p := by
  obtain ⟨ps,qs,hS,hP,hQ⟩ := C.sourceOverlap_approached_by_positive_pairs p hp
  have hG : SharesPositiveLimit (C.source.affineNormalizedBodySewingPatch C.source_valid v)
      (C.target.affineNormalizedBodySewingPatch C.target_valid w) p (C.transition p) :=
    ⟨ps,qs,fun k ↦ ⟨(hS k).1,(hS k).2.1,heq_of_cast C.arity_eq (hS k).2.2⟩,hP,hQ⟩
  have hPos := C.symm.sourceOverlap_nonnegative ((C.transition_maps_and_inverse p hp).1)
  exact C.extTransition_eq_on_graph v w p (C.sourceOverlap_nonnegative hp) (C.transition p) hPos hG

end AffineChartPair

private theorem affineNormalizedBodyAtlas_forall₂
    (P : ∀ q b n m q' b' n' m', SewingPatch O q b n m → SewingPatch O q' b' n' m' → Prop)
    (h : ∀ (T T' : DomainTree O) (hT : T.Valid) (hT' : T'.Valid) (v : Fin (T.edges+1)) (w : Fin (T'.edges+1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v) T'.edges T'.bodyCount T'.sewnArity (T'.arity w)
        (T.affineNormalizedBodySewingPatch hT v) (T'.affineNormalizedBodySewingPatch hT' w)) :
    ∀ q b n m (A : SewingPatch O q b n m), A ∈ affineNormalizedBodyAtlas O q b n m →
      ∀ q' b' n' m' (B : SewingPatch O q' b' n' m'), B ∈ affineNormalizedBodyAtlas O q' b' n' m' →
        P q b n m q' b' n' m' A B := by
  apply affineNormalizedBodyAtlas_forall
  intro T hT v
  exact affineNormalizedBodyAtlas_forall _ (fun T' hT' w ↦ h T T' hT hT' v w)

set_option maxHeartbeats 1800000 in
private theorem affineLimitTransition_eq_of_positive {q b q' b' n n' m m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (hA : A ∈ affineNormalizedBodyAtlas O q b n m) (hB : B ∈ affineNormalizedBodyAtlas O q' b' n' m')
    (hn : n = n') (p : SewingParameters q b) (p' : SewingParameters q' b')
    (hp : SewingPositive p) (hp' : SewingPositive p') (he : HEq (A.parentDomain p) (B.parentDomain p')) :
    affineLimitTransition A B p = p' := by
  revert hn p p' hp hp' he
  refine affineNormalizedBodyAtlas_forall₂ (fun _ _ n _ _ _ n' _ A B ↦ n = n' →
    ∀ p p', SewingPositive p → SewingPositive p' →
      HEq (A.parentDomain p) (B.parentDomain p') → affineLimitTransition A B p = p') ?_
    q b n m A hA q' b' n' m' B hB
  intro T T' hT hT' v w hArity p p' hp hp' he
  let C : AffineChartPair O := ⟨T,T',hT,hT',hArity⟩
  have hGraph : SharesPositiveLimit (T.affineNormalizedBodySewingPatch hT v)
      (T'.affineNormalizedBodySewingPatch hT' w) p p' :=
    ⟨fun _ ↦ p, fun _ ↦ p', fun _ ↦ ⟨hp,hp',he⟩, tendsto_const_nhds,tendsto_const_nhds⟩
  exact (C.extTransition_eq_on_graph v w p (fun e ↦ (hp e).le) p' (fun e ↦ (hp' e).le) hGraph).trans
    (C.transition_eq_of_parent_eq p p' hp hp' (cast_of_heq hArity he))

set_option maxHeartbeats 1800000 in
private theorem affineLimitTransition_overlap {q b q' b' n n' m m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (hA : A ∈ affineNormalizedBodyAtlas O q b n m) (hB : B ∈ affineNormalizedBodyAtlas O q' b' n' m')
    (hn : n = n') (p : SewingParameters q b) (p' : SewingParameters q' b')
    (hp : ∀ e, 0 ≤ p.1 e) (hp' : ∀ e, 0 ≤ p'.1 e) (h : SharesPositiveLimit A B p p') :
    affineLimitTransition A B p = p' ∧
    ∃ (U : Set (SewingParameters q b)) (V : Set (SewingParameters q' b')),
      p ∈ U ∧ p' ∈ V ∧
      U ⊆ {x | ∀ e, 0 ≤ x.1 e} ∧ V ⊆ {x | ∀ e, 0 ≤ x.1 e} ∧
      IsOpen {x : {x : SewingParameters q b | ∀ e, 0 ≤ x.1 e} | x.val ∈ U} ∧
      IsOpen {x : {x : SewingParameters q' b' | ∀ e, 0 ≤ x.1 e} | x.val ∈ V} ∧
      ContDiffOn ℝ ∞ (affineLimitTransition A B) U ∧
      ContDiffOn ℝ ∞ (affineLimitTransition B A) V ∧
      ∃ e : U ≃ₜ V, (∀ x, (e x).val = affineLimitTransition A B x.val) ∧
        (∀ x, (e.symm x).val = affineLimitTransition B A x.val) := by
  revert hn p p' hp hp' h
  refine affineNormalizedBodyAtlas_forall₂ (fun q b n _ q' b' n' _ A B ↦ n = n' →
    ∀ p p', (∀ e, 0 ≤ p.1 e) → (∀ e, 0 ≤ p'.1 e) → SharesPositiveLimit A B p p' →
    affineLimitTransition A B p = p' ∧
    ∃ (U : Set (SewingParameters q b)) (V : Set (SewingParameters q' b')),
      p ∈ U ∧ p' ∈ V ∧
      U ⊆ {x | ∀ e, 0 ≤ x.1 e} ∧ V ⊆ {x | ∀ e, 0 ≤ x.1 e} ∧
      IsOpen {x : {x : SewingParameters q b | ∀ e, 0 ≤ x.1 e} | x.val ∈ U} ∧
      IsOpen {x : {x : SewingParameters q' b' | ∀ e, 0 ≤ x.1 e} | x.val ∈ V} ∧
      ContDiffOn ℝ ∞ (affineLimitTransition A B) U ∧
      ContDiffOn ℝ ∞ (affineLimitTransition B A) V ∧
      ∃ e : U ≃ₜ V, (∀ x, (e x).val = affineLimitTransition A B x.val) ∧
        (∀ x, (e.symm x).val = affineLimitTransition B A x.val)) ?_ q b n m A hA q' b' n' m' B hB
  intro T T' hT hT' v w hArity p p' hp hp' h
  let C : AffineChartPair O := ⟨T,T',hT,hT',hArity⟩
  obtain ⟨ps,qs,hSeq,hpLim,hqLim⟩ := h
  obtain ⟨hEq,_,hpU,hqV⟩ := C.cornerOverlap_of_shared_limit p p' hp hp' ps qs
    (fun k ↦ (hSeq k).1) (fun k ↦ (hSeq k).2.1) (fun k ↦ cast_of_heq hArity (hSeq k).2.2) hpLim hqLim
  have hAeq := C.extTransition_eq_on_sourceOverlap v w
  have hBeq := C.symm.extTransition_eq_on_sourceOverlap w v
  refine ⟨(hAeq p hpU).trans hEq,C.sourceOverlap,C.symm.sourceOverlap,hpU,hqV,
    C.sourceOverlap_nonnegative,C.symm.sourceOverlap_nonnegative,C.sourceOverlap_relOpen,C.symm.sourceOverlap_relOpen,
    C.contDiffOn_transition_sourceOverlap.congr hAeq,C.symm.contDiffOn_transition_sourceOverlap.congr hBeq,
    C.overlapHomeomorph,fun x ↦ (hAeq x.val x.property).symm,fun x ↦ (hBeq x.val x.property).symm⟩

/-- The full corner-overlap clause for the actual signed normalized atlas. -/
theorem affineNormalizedBodyAtlas_cornerOverlap (O : Type) :
    CornerOverlapRealization (affineNormalizedBodyAtlas O) (affineNormalizedBodyCornerTransition O) := by
  constructor
  · intro q b n m A B hA hB _ p p' hp hp' h
    obtain ⟨ps,qs,hP,hps,hqs⟩ := h
    have hG : SharesPositiveLimit A B p p' :=
      ⟨ps,qs,fun k ↦ ⟨(hP k).1,(hP k).2.1,heq_of_eq (hP k).2.2⟩,hps,hqs⟩
    exact affineLimitTransition_overlap A B hA hB rfl p p' hp hp' hG
  · intro q b q' b' n m m' A B hA hB _
    refine ⟨affineLimitTransition A B,affineLimitTransition B A,?_,?_⟩
    · intro p p' hp hp' h
      exact ⟨affineLimitTransition_eq_of_positive A B hA hB rfl p p' hp hp' (heq_of_eq h),
        affineLimitTransition_eq_of_positive B A hB hA rfl p' p hp' hp (heq_of_eq h.symm)⟩
    · intro p p' hp hp' h
      obtain ⟨ps,qs,hP,hps,hqs⟩ := h
      have hG : SharesPositiveLimit A B p p' :=
        ⟨ps,qs,fun k ↦ ⟨(hP k).1,(hP k).2.1,heq_of_eq (hP k).2.2⟩,hps,hqs⟩
      obtain ⟨hT,U,V,hu,hv,hUN,hVN,hUO,hVO,hUS,hVS,e,he,hi⟩ :=
        affineLimitTransition_overlap A B hA hB rfl p p' hp hp' hG
      exact ⟨U,V,hu,hv,hUN,hVN,hUO,hVO,hUS,hVS,hT,e,he,hi⟩

theorem affineNormalizedBodyCornerTransition_eq {q b n m : ℕ}
    (A B : SewingPatch O q b n m)
    (hA : A ∈ affineNormalizedBodyAtlas O q b n m) (hB : B ∈ affineNormalizedBodyAtlas O q b n m)
    (p p' : SewingParameters q b) (hp : SewingPositive p) (hp' : SewingPositive p')
    (h : A.parentDomain p = B.parentDomain p') :
    affineNormalizedBodyCornerTransition O q b n m A B p = p' :=
  affineLimitTransition_eq_of_positive A B hA hB rfl p p' hp hp' (heq_of_eq h)

/-- The same total transition also gives the actual positive embedded
overlap condition. -/
theorem affineNormalizedBodyAtlas_overlap_withCorners (O : Type) :
    PlumbingOverlapRealization (affineNormalizedBodyAtlas O) (affineNormalizedBodyCornerTransition O) := by
  intro q b n m A B hA hB p p' hp hp' h
  exact ⟨affineNormalizedBodyCornerTransition_eq A B hA hB p p' hp hp' h,
    (affineNormalizedBodyAtlas_overlap O q b n m A B hA hB p p' hp hp' h).2⟩

end JainFirst.NativeInterface.V2

