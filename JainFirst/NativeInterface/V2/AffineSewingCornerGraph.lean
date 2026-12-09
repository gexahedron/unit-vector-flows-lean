module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerOverlap
import all JainFirst.NativeInterface.V2.AffineCenteredCornerOverlap
import all JainFirst.NativeInterface.V2.AffineReparametrizedAtlasOverlap
import all JainFirst.NativeInterface.V2.AffineReparametrizedLimitGraph
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineAtlasCornerOverlap
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.NormalizedArityCoordinates
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Sequences

/-! The closure of the actual positive parent graph defines consistent
identifications at all corners of the harmonic centered sewing atlas. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Two chart parameters have a common limit of actual positive parents. -/
def SewingSharedParentLimit {q b n m q' b' n' m' : ℕ}
    (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (p : SewingParameters q b) (p' : SewingParameters q' b') : Prop :=
  SharesPositiveLimit A B p p'

namespace SewingSharedParentLimit

variable {q b n m q' b' n' m' : ℕ}
  {A : SewingPatch O q b n m} {B : SewingPatch O q' b' n' m'}
  {p : SewingParameters q b} {p' : SewingParameters q' b'}

theorem symm (h : SewingSharedParentLimit A B p p') : SewingSharedParentLimit B A p' p := by
  obtain ⟨ps,qs,hS,hP,hQ⟩ := h
  exact ⟨qs,ps,fun k ↦ ⟨(hS k).2.1,(hS k).1,(hS k).2.2.symm⟩,hQ,hP⟩

theorem refl (A : SewingPatch O q b n m) (p : SewingParameters q b) (hp : ∀ e, 0 ≤ p.1 e) :
    SewingSharedParentLimit A A p p := by
  obtain ⟨ps,hps,hlim⟩ := mem_closure_iff_seq_limit.1 (sewingNonnegative_mem_closure_positive p hp)
  exact ⟨ps,ps,fun k ↦ ⟨hps k,hps k,HEq.rfl⟩,hlim,hlim⟩

theorem nonnegative (h : SewingSharedParentLimit A B p p') :
    (∀ e, 0 ≤ p.1 e) ∧ ∀ e, 0 ≤ p'.1 e := by
  obtain ⟨ps,qs,hS,hP,hQ⟩ := h
  constructor
  · intro e
    have hE : Continuous (fun s : SewingParameters q b ↦ s.1 e) :=
      (continuous_apply e).comp continuous_fst
    exact ge_of_tendsto' (hE.continuousAt.tendsto.comp hP) (fun k ↦ ((hS k).1 e).le)
  · intro e
    have hE : Continuous (fun s : SewingParameters q' b' ↦ s.1 e) :=
      (continuous_apply e).comp continuous_fst
    exact ge_of_tendsto' (hE.continuousAt.tendsto.comp hQ) (fun k ↦ ((hS k).2.1 e).le)

/-- The matching relation is the closure of the positive graph in the
product of the two signed parameter spaces. -/
theorem iff_mem_closure :
    SewingSharedParentLimit A B p p' ↔
      (p,p') ∈ closure {s : SewingParameters q b × SewingParameters q' b' |
        SewingPositive s.1 ∧ SewingPositive s.2 ∧ HEq (A.parentDomain s.1) (B.parentDomain s.2)} := by
  constructor
  · rintro ⟨ps,qs,hS,hP,hQ⟩
    exact mem_closure_iff_seq_limit.2 ⟨fun k ↦ (ps k,qs k),hS,hP.prodMk_nhds hQ⟩
  · intro h
    obtain ⟨ss,hS,hlim⟩ := mem_closure_iff_seq_limit.1 h
    exact ⟨fun k ↦ (ss k).1,fun k ↦ (ss k).2,hS,
      continuous_fst.continuousAt.tendsto.comp hlim,continuous_snd.continuousAt.tendsto.comp hlim⟩

theorem isClosed (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m') :
    IsClosed {s : SewingParameters q b × SewingParameters q' b' | SewingSharedParentLimit A B s.1 s.2} := by
  have hEq : {s : SewingParameters q b × SewingParameters q' b' | SewingSharedParentLimit A B s.1 s.2} =
      closure {s : SewingParameters q b × SewingParameters q' b' |
        SewingPositive s.1 ∧ SewingPositive s.2 ∧ HEq (A.parentDomain s.1) (B.parentDomain s.2)} := by
    ext s
    exact iff_mem_closure
  rw [hEq]
  exact isClosed_closure

end SewingSharedParentLimit

namespace AffineReparametrizedPatchFamily

variable (F : AffineReparametrizedPatchFamily O)

private theorem sharedParentLimit_overlap (C : AffineChartPair O)
    (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter) (p' : C.TargetParameter)
    (h : SewingSharedParentLimit (F.patch C.source C.source_valid v)
      (F.patch C.target C.target_valid w) p p') :
    let S := F.reparam C.source C.source_valid
    let S' := F.reparam C.target C.target_valid
    p ∈ C.reparamOverlap S S' ∧ C.reparamTransition S S' p = p' := by
  let S := F.reparam C.source C.source_valid
  let S' := F.reparam C.target C.target_valid
  obtain ⟨hp,hp'⟩ := h.nonnegative
  obtain ⟨ps,qs,hS,hP,hQ⟩ := h
  have hc := C.reparamCornerOverlap_of_shared_limit S S' p p' hp hp' ps qs
    (fun k ↦ (hS k).1) (fun k ↦ (hS k).2.1)
    (fun k ↦ C.reparam_parent_eq S S' (F.patch C.source C.source_valid v) (F.patch C.target C.target_valid w)
      (F.parent_eq C.source C.source_valid v) (F.parent_eq C.target C.target_valid w)
      (ps k) (qs k) (hS k).1 (hS k).2.1 (hS k).2.2) hP hQ
  exact ⟨hc.2.2.1,hc.1⟩

private theorem reparamTransition_matches_positive (C : AffineChartPair O)
    (v : Fin (C.source.edges+1)) (w : Fin (C.target.edges+1))
    (p : C.SourceParameter) (hp : SewingPositive p)
    (hU : p ∈ C.reparamOverlap (F.reparam C.source C.source_valid) (F.reparam C.target C.target_valid)) :
    let q := C.reparamTransition (F.reparam C.source C.source_valid) (F.reparam C.target C.target_valid) p
    SewingPositive q ∧ HEq ((F.patch C.source C.source_valid v).parentDomain p)
      ((F.patch C.target C.target_valid w).parentDomain q) := by
  let S := F.reparam C.source C.source_valid
  let S' := F.reparam C.target C.target_valid
  let q := C.reparamTransition S S' p
  obtain ⟨hq,he⟩ := C.reparamTransition_positive_parent S S' p hp hU
  exact ⟨hq,(heq_of_eq (F.parent_eq C.source C.source_valid v p hp)).trans
    ((heq_of_cast C.arity_eq he.symm).trans (heq_of_eq (F.parent_eq C.target C.target_valid w q hq)).symm)⟩

private theorem reparamTransition_tendsto_on_overlap (C : AffineChartPair O)
    (p : C.SourceParameter) (p' : C.TargetParameter)
    (h : p ∈ C.reparamOverlap (F.reparam C.source C.source_valid) (F.reparam C.target C.target_valid))
    (he : C.reparamTransition (F.reparam C.source C.source_valid) (F.reparam C.target C.target_valid) p = p')
    (ps : ℕ → C.SourceParameter)
    (hps : ∀ k, ps k ∈ C.reparamOverlap (F.reparam C.source C.source_valid) (F.reparam C.target C.target_valid))
    (hlim : Tendsto ps atTop (𝓝 p)) :
    Tendsto (fun k ↦ C.reparamTransition (F.reparam C.source C.source_valid)
      (F.reparam C.target C.target_valid) (ps k)) atTop (𝓝 p') := by
  let S := F.reparam C.source C.source_valid
  let S' := F.reparam C.target C.target_valid
  have hs : Tendsto ps atTop (𝓝[C.reparamOverlap S S'] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hps⟩
  have ht : Tendsto (C.reparamTransition S S' ∘ ps) atTop (𝓝 (C.reparamTransition S S' p)) :=
    ((C.contDiffOn_reparamTransition S S').continuousOn _ h).tendsto.comp hs
  have hEq : C.reparamTransition S S' p = p' := he
  rw [hEq] at ht
  exact ht

set_option maxHeartbeats 1800000 in
/-- Two graph limits compose by taking one positive sequence in the
intersection of the two signed overlap neighborhoods of the middle corner. -/
theorem sharedParentLimit_trans
    (T U V : DomainTree O) (hT : T.Valid) (hU : U.Valid) (hV : V.Valid)
    (v : Fin (T.edges+1)) (w : Fin (U.edges+1)) (a : Fin (V.edges+1))
    (hTU : T.sewnArity = U.sewnArity) (hUV : U.sewnArity = V.sewnArity)
    (p : SewingParameters T.edges T.bodyCount) (q : SewingParameters U.edges U.bodyCount)
    (r : SewingParameters V.edges V.bodyCount)
    (hL : SewingSharedParentLimit (F.patch T hT v) (F.patch U hU w) p q)
    (hR : SewingSharedParentLimit (F.patch U hU w) (F.patch V hV a) q r) :
    SewingSharedParentLimit (F.patch T hT v) (F.patch V hV a) p r := by
  let L : AffineChartPair O := ⟨U,T,hU,hT,hTU.symm⟩
  let R : AffineChartPair O := ⟨U,V,hU,hV,hUV⟩
  let P := F.reparam T hT
  let Q := F.reparam U hU
  let S := F.reparam V hV
  obtain ⟨hQL,hLp⟩ := F.sharedParentLimit_overlap L w v q p hL.symm
  obtain ⟨hQR,hRr⟩ := F.sharedParentLimit_overlap R w a q r hR
  let N := L.reparamSignedOverlap Q P ∩ R.reparamSignedOverlap Q S
  have hN : IsOpen N := (L.isOpen_reparamSignedOverlap Q P).inter (R.isOpen_reparamSignedOverlap Q S)
  have hqN : q ∈ N := ⟨⟨hQL.1.2,hQL.2⟩,⟨hQR.1.2,hQR.2⟩⟩
  have hCl : q ∈ closure ({x : SewingParameters U.edges U.bodyCount | SewingPositive x} ∩ N) :=
    hN.closure_inter ⟨sewingNonnegative_mem_closure_positive q hL.nonnegative.2,hqN⟩
  obtain ⟨qs,hqs,hqlim⟩ := mem_closure_iff_seq_limit.1 hCl
  have hInL (k : ℕ) : qs k ∈ L.reparamOverlap Q P :=
    ⟨⟨fun e ↦ ((Q.positive_iff (qs k)).2 (hqs k).1 e).le,(hqs k).2.1.1⟩,(hqs k).2.1.2⟩
  have hInR (k : ℕ) : qs k ∈ R.reparamOverlap Q S :=
    ⟨⟨fun e ↦ ((Q.positive_iff (qs k)).2 (hqs k).1 e).le,(hqs k).2.2.1⟩,(hqs k).2.2.2⟩
  refine ⟨fun k ↦ L.reparamTransition Q P (qs k),fun k ↦ R.reparamTransition Q S (qs k),?_,
    F.reparamTransition_tendsto_on_overlap L q p hQL hLp qs hInL hqlim,
    F.reparamTransition_tendsto_on_overlap R q r hQR hRr qs hInR hqlim⟩
  intro k
  obtain ⟨hPL,hParentL⟩ := F.reparamTransition_matches_positive L w v (qs k) (hqs k).1 (hInL k)
  obtain ⟨hPR,hParentR⟩ := F.reparamTransition_matches_positive R w a (qs k) (hqs k).1 (hInR k)
  exact ⟨hPL,hPR,hParentL.symm.trans hParentR⟩

theorem sharedParentLimit_target_unique
    {q b n m q' b' n' m' : ℕ} (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (hA : A ∈ F.atlas q b n m) (hB : B ∈ F.atlas q' b' n' m') (hn : n = n')
    (p : SewingParameters q b) (p' p'' : SewingParameters q' b')
    (h' : SewingSharedParentLimit A B p p') (h'' : SewingSharedParentLimit A B p p'') : p' = p'' := by
  have h1 := (F.limitTransition_overlap A B hA hB hn p p' h'.nonnegative.1 h'.nonnegative.2 h').1
  have h2 := (F.limitTransition_overlap A B hA hB hn p p'' h''.nonnegative.1 h''.nonnegative.2 h'').1
  exact h1.symm.trans h2

end AffineReparametrizedPatchFamily

/-- The literal shared harmonic patches have transitive closed-graph
identifications at every pair of matching corners. -/
theorem affineNormalizedCentered_sharedParentLimit_trans
    (T U V : DomainTree O) (hT : T.Valid) (hU : U.Valid) (hV : V.Valid)
    (v : Fin (T.edges+1)) (w : Fin (U.edges+1)) (a : Fin (V.edges+1))
    (hTU : T.sewnArity = U.sewnArity) (hUV : U.sewnArity = V.sewnArity)
    (p : SewingParameters T.edges T.bodyCount) (q : SewingParameters U.edges U.bodyCount)
    (r : SewingParameters V.edges V.bodyCount)
    (hL : SewingSharedParentLimit (T.affineNormalizedCenteredSewingPatch hT v)
      (U.affineNormalizedCenteredSewingPatch hU w) p q)
    (hR : SewingSharedParentLimit (U.affineNormalizedCenteredSewingPatch hU w)
      (V.affineNormalizedCenteredSewingPatch hV a) q r) :
    SewingSharedParentLimit (T.affineNormalizedCenteredSewingPatch hT v)
      (V.affineNormalizedCenteredSewingPatch hV a) p r :=
  (affineCenteredCornerFamily O).sharedParentLimit_trans T U V hT hU hV v w a hTU hUV p q r hL hR

theorem affineNormalizedCenteredAtlas_sharedParentLimit_target_unique
    {q b n m q' b' n' m' : ℕ} (A : SewingPatch O q b n m) (B : SewingPatch O q' b' n' m')
    (hA : A ∈ affineNormalizedCenteredAtlas O q b n m) (hB : B ∈ affineNormalizedCenteredAtlas O q' b' n' m')
    (hn : n = n') (p : SewingParameters q b) (p' p'' : SewingParameters q' b')
    (h' : SewingSharedParentLimit A B p p') (h'' : SewingSharedParentLimit A B p p'') : p' = p'' := by
  rw [← affineCenteredCornerFamily_atlas O] at hA hB
  exact (affineCenteredCornerFamily O).sharedParentLimit_target_unique A B hA hB hn p p' p'' h' h''

end JainFirst.NativeInterface.V2
