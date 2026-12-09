module

public import JainFirst.NativeInterface.V2.AffineReparametrizedLimitGraph
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineReparametrizedLimitGraph
import all JainFirst.NativeInterface.V2.AffineAtlasCornerOverlap
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-! Corner overlap on atlas patches whose actual positive parents are
the original affine parents in smooth signed sewing coordinates. -/

open Filter Function Set Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- Actual patch data and the signed change to the original affine sewing
coordinates, with the exact normalized parent equality on positive points. -/
structure AffineReparametrizedPatchFamily (O : Type) where
  patch (T : DomainTree O) :
    T.Valid → ∀ v : Fin (T.edges + 1), SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v)
  reparam (T : DomainTree O) : T.Valid → SignedSewingReparametrization T.edges T.bodyCount
  parent_eq (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
      (p : SewingParameters T.edges T.bodyCount) :
    SewingPositive p → (patch T hT v).parentDomain p = (T.affineNormalizedBodyParent hT ((reparam T hT).chart p)).val

namespace AffineReparametrizedPatchFamily

variable {O : Type} (F : AffineReparametrizedPatchFamily O)

/-- The patches for every actual valid tree and specified component. -/
def atlas (q b n m : ℕ) : Set (SewingPatch O q b n m) :=
  {A | ∃ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)),
    q = T.edges ∧ b = T.bodyCount ∧ n = T.sewnArity ∧ m = T.arity v ∧ HEq A (F.patch T hT v)}

private theorem atlas_forall (P : ∀ q b n m, SewingPatch O q b n m → Prop)
    (h : ∀ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v) (F.patch T hT v)) :
    ∀ q b n m A, A ∈ F.atlas q b n m → P q b n m A := by
  intro q b n m A hA
  obtain ⟨T,hT,v,rfl,rfl,rfl,rfl,hEq⟩ := hA
  rw [eq_of_heq hEq]
  exact h T hT v

private theorem atlas_forall₂
    (P : ∀ q b n m q' b' n' m', SewingPatch O q b n m → SewingPatch O q' b' n' m' → Prop)
    (h : ∀ (T T' : DomainTree O) (hT : T.Valid) (hT' : T'.Valid) (v : Fin (T.edges+1)) (w : Fin (T'.edges+1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v) T'.edges T'.bodyCount T'.sewnArity (T'.arity w)
        (F.patch T hT v) (F.patch T' hT' w)) :
    ∀ q b n m (A : SewingPatch O q b n m), A ∈ F.atlas q b n m →
      ∀ q' b' n' m' (B : SewingPatch O q' b' n' m'), B ∈ F.atlas q' b' n' m' →
        P q b n m q' b' n' m' A B := by
  apply F.atlas_forall
  intro T hT v
  exact F.atlas_forall _ (fun T' hT' w ↦ h T T' hT hT' v w)

/-- For charts with equal sewn arity, the raw corner transition expressed
in the prepared coordinates gives the actual reparametrized graph value. -/
private theorem limitTransition_eq_conjugate
    (C : AffineChartPair O) (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter)
    (hp : p ∈ C.reparamOverlap (F.reparam C.source C.source_valid)
      (F.reparam C.target C.target_valid)) :
    affineLimitTransition (F.patch C.source C.source_valid v)
      (F.patch C.target C.target_valid w) p =
        (F.reparam C.target C.target_valid).chart.symm
          (affineLimitTransition (C.source.affineNormalizedBodySewingPatch C.source_valid v)
            (C.target.affineNormalizedBodySewingPatch C.target_valid w)
            ((F.reparam C.source C.source_valid).chart p)) :=
  C.reparam_extTransition_eq_conjugate (F.reparam C.source C.source_valid)
    (F.reparam C.target C.target_valid)
    (F.patch C.source C.source_valid v)
    (F.patch C.target C.target_valid w)
    (F.parent_eq C.source C.source_valid v)
    (F.parent_eq C.target C.target_valid w) v w p hp

set_option maxHeartbeats 1800000 in
private theorem limitTransition_eq_of_positive {q b q' b' n n' m m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (hA : A ∈ F.atlas q b n m) (hB : B ∈ F.atlas q' b' n' m')
    (hn : n = n') (p : SewingParameters q b) (p' : SewingParameters q' b')
    (hp : SewingPositive p) (hp' : SewingPositive p') (he : HEq (A.parentDomain p) (B.parentDomain p')) :
    affineLimitTransition A B p = p' := by
  revert hn p p' hp hp' he
  refine F.atlas_forall₂ (fun _ _ n _ _ _ n' _ A B ↦ n = n' →
    ∀ p p', SewingPositive p → SewingPositive p' →
      HEq (A.parentDomain p) (B.parentDomain p') → affineLimitTransition A B p = p') ?_
    q b n m A hA q' b' n' m' B hB
  intro T T' hT hT' v w hArity p p' hp hp' he
  let C : AffineChartPair O := ⟨T,T',hT,hT',hArity⟩
  exact C.reparam_extTransition_eq_of_positive (F.reparam T hT)
    (F.reparam T' hT') (F.patch T hT v)
    (F.patch T' hT' w) (F.parent_eq T hT v)
    (F.parent_eq T' hT' w) p p' hp hp' he

set_option maxHeartbeats 1800000 in
private theorem limitTransition_overlap {q b q' b' n n' m m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (hA : A ∈ F.atlas q b n m) (hB : B ∈ F.atlas q' b' n' m')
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
  refine F.atlas_forall₂ (fun q b n _ q' b' n' _ A B ↦ n = n' →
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
  exact C.reparam_extTransition_overlap (F.reparam T hT)
    (F.reparam T' hT') (F.patch T hT v)
    (F.patch T' hT' w) (F.parent_eq T hT v)
    (F.parent_eq T' hT' w) p p' hp hp' h

/-- The corners of the reparametrized atlas inherit smooth overlap and
exact inversion, including between charts of different edge counts. -/
theorem cornerOverlap :
    CornerOverlapRealization F.atlas (affineNormalizedBodyCornerTransition O) := by
  constructor
  · intro q b n m A B hA hB _ p p' hp hp' h
    obtain ⟨ps,qs,hP,hps,hqs⟩ := h
    have hG : SharesPositiveLimit A B p p' :=
      ⟨ps,qs,fun k ↦ ⟨(hP k).1,(hP k).2.1,heq_of_eq (hP k).2.2⟩,hps,hqs⟩
    exact F.limitTransition_overlap A B hA hB rfl p p' hp hp' hG
  · intro q b q' b' n m m' A B hA hB _
    refine ⟨affineLimitTransition A B,affineLimitTransition B A,?_,?_⟩
    · intro p p' hp hp' h
      exact ⟨F.limitTransition_eq_of_positive A B hA hB rfl p p' hp hp' (heq_of_eq h),
        F.limitTransition_eq_of_positive B A hB hA rfl p' p hp' hp (heq_of_eq h.symm)⟩
    · intro p p' hp hp' h
      obtain ⟨ps,qs,hP,hps,hqs⟩ := h
      have hG : SharesPositiveLimit A B p p' :=
        ⟨ps,qs,fun k ↦ ⟨(hP k).1,(hP k).2.1,heq_of_eq (hP k).2.2⟩,hps,hqs⟩
      obtain ⟨hT,U,V,hu,hv,hUN,hVN,hUO,hVO,hUS,hVS,e,he,hi⟩ :=
        F.limitTransition_overlap A B hA hB rfl p p' hp hp' hG
      exact ⟨U,V,hu,hv,hUN,hVN,hUO,hVO,hUS,hVS,hT,e,he,hi⟩

theorem cornerTransition_eq {q b n m : ℕ}
    (A B : SewingPatch O q b n m)
    (hA : A ∈ F.atlas q b n m) (hB : B ∈ F.atlas q b n m)
    (p p' : SewingParameters q b) (hp : SewingPositive p) (hp' : SewingPositive p')
    (h : A.parentDomain p = B.parentDomain p') :
    affineNormalizedBodyCornerTransition O q b n m A B p = p' :=
  F.limitTransition_eq_of_positive A B hA hB rfl p p' hp hp' (heq_of_eq h)

/-- The corner transition also gives the positive embedded overlap with
the actual relative disc gauges. -/
theorem positiveOverlap (H : PlumbingRealization F.atlas) :
    PlumbingOverlapRealization F.atlas (affineNormalizedBodyCornerTransition O) := by
  intro q b n m A B hA hB p p' hp hp' h
  refine ⟨F.cornerTransition_eq A B hA hB p p' hp hp' h,?_⟩
  obtain ⟨g,hg⟩ := (H.2.2.2 q b n m A hA).2.2.2.2 p hp
  obtain ⟨g',hg'⟩ := (H.2.2.2 q b n m B hB).2.2.2.2 p' hp'
  let f := g.trans g'.symm
  refine ⟨f, fun z hz hz' ↦ ?_⟩
  have hzS : z ∈ (A.componentDomain p).surface := (H.2.1 q b n m A hA p hp).2.2.1 hz
  have hy := g.mapsTo_closed hzS.1
  calc
    A.embed p z = g.toFun z := hg hz
    _ = g'.toFun (f.toFun z) := (g'.inverse.2 hy).symm
    _ = B.embed p' (f.toFun z) := (hg' hz').symm

end AffineReparametrizedPatchFamily

end JainFirst.NativeInterface.V2
