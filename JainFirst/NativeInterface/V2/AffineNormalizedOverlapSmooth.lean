module

public import JainFirst.NativeInterface.V2.AffineNormalizedInteriorChart
public import JainFirst.NativeInterface.V2.AffineNormalizedPatchOverlap
import all JainFirst.NativeInterface.V2.AffineNormalizedInteriorChart
import all JainFirst.NativeInterface.V2.AffineNormalizedPatchOverlap
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
import all JainFirst.NativeInterface.V2.AffineRecoverySmooth
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
The exact transition on an actual positive overlap is smooth. The overlap
sets are open, and the transition is the composition of the actual charts.
-/

open Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {q b n m : ℕ}

/-- The source of the actual positive overlap of two normalized patches. -/
def affineNormalizedBodyPositiveOverlap (C C' : SewingPatch O q b n m) : Set (SewingParameters q b) :=
  {p | SewingPositive p ∧ ∃ p', SewingPositive p' ∧ C.parentDomain p = C'.parentDomain p'}

private theorem positiveOverlap_eq_inter (C C' : SewingPatch O q b n m)
    (E F : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n))
    (hE : E.source = {p | SewingPositive p}) (hF : F.source = {p | SewingPositive p})
    (hED : ∀ p ∈ E.source, C.parentDomain p = (E p).val)
    (hFD : ∀ p ∈ F.source, C'.parentDomain p = (F p).val) :
    affineNormalizedBodyPositiveOverlap C C' = E.source ∩ E ⁻¹' F.target := by
  ext p
  constructor
  · rintro ⟨hp, r, hr, hD⟩
    have hpE : p ∈ E.source := by rwa [hE]
    have hrF : r ∈ F.source := by rwa [hF]
    have hEq : E p = F r := Subtype.ext ((hED p hpE).symm.trans (hD.trans (hFD r hrF)))
    refine ⟨hpE, ?_⟩
    change E p ∈ F.target
    rw [hEq]
    exact F.map_source hrF
  · rintro ⟨hp, hr⟩
    let r := F.symm (E p)
    have hrF : r ∈ F.source := F.map_target hr
    have hEq : F r = E p := F.right_inv hr
    have hpE : SewingPositive p := by rwa [hE] at hp
    have hrP : SewingPositive r := by rwa [hF] at hrF
    exact ⟨hpE, r, hrP, (hED p hp).trans ((congrArg Subtype.val hEq.symm).trans (hFD r hrF).symm)⟩

/-- Positive overlaps are open in the full real parameter space. -/
theorem isOpen_affineNormalizedBodyPositiveOverlap (C C' : SewingPatch O q b n m)
    (hC : C ∈ affineNormalizedBodyAtlas O q b n m) (hC' : C' ∈ affineNormalizedBodyAtlas O q b n m) :
    IsOpen (affineNormalizedBodyPositiveOverlap C C') := by
  obtain ⟨_, E, hE, hED, _⟩ := affineNormalizedBodyAtlas_exactCoordinates O q b n m C hC
  obtain ⟨_, F, hF, hFD, _⟩ := affineNormalizedBodyAtlas_exactCoordinates O q b n m C' hC'
  rw [positiveOverlap_eq_inter C C' E F hE hF (fun p hp ↦ (hED p hp).2) (fun p hp ↦ (hFD p hp).2)]
  exact E.continuousOn.isOpen_inter_preimage E.open_source F.open_target

private theorem atlas_parent_angle_contDiffOn (q b n m : ℕ) (C : SewingPatch O q b n m)
    (hC : C ∈ affineNormalizedBodyAtlas O q b n m) :
    ContDiffOn ℝ ∞ (fun p ↦ (C.parentDomain p).angle) {p | SewingPositive p} :=
  affineNormalizedBodyAtlas_forall
    (fun _ _ _ _ C ↦ ContDiffOn ℝ ∞ (fun p ↦ (C.parentDomain p).angle) {p | SewingPositive p})
    (fun T hT _ ↦ T.affineNormalizedBodyParent_angle_contDiffOn_positive hT) q b n m C hC

private theorem positiveOverlap_contDiff_target (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (C : SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v))
    (hC : C ∈ affineNormalizedBodyAtlas O T.edges T.bodyCount T.sewnArity (T.arity v)) :
    let C' := T.affineNormalizedBodySewingPatch hT v
    ContDiffOn ℝ ∞ (affineNormalizedBodyTransition O T.edges T.bodyCount T.sewnArity (T.arity v) C C')
      (affineNormalizedBodyPositiveOverlap C C') := by
  let C' := T.affineNormalizedBodySewingPatch hT v
  let S := affineNormalizedBodyPositiveOverlap C C'
  have hd : ContDiffOn ℝ ∞ (fun p ↦ (C.parentDomain p).angle) S :=
    (atlas_parent_angle_contDiffOn T.edges T.bodyCount T.sewnArity (T.arity v) C hC).mono (fun _ hp ↦ hp.1)
  have hr : ∀ p ∈ S, ∀ e, T.recoverySewingScale hT (C.parentDomain p) e < 1 / 4 := by
    intro p hp e
    obtain ⟨p', hp', hDom⟩ := hp.2
    rw [hDom]
    change T.recoverySewingScale hT (T.affineNormalizedBodyParent hT p').val e < 1 / 4
    rw [(T.affineNormalizedBodyParent_recover_scales_bodies hT p' hp').1 e]
    exact oneNodeScale_lt _
  refine (T.contDiffOn_recoveryCoordinates_of_angles hT hd hr).congr ?_
  intro p hp
  obtain ⟨p', hp', hDom⟩ := hp.2
  have hC' : C' ∈ affineNormalizedBodyAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T, hT, v, rfl, rfl, rfl, rfl, HEq.rfl⟩
  rw [affineNormalizedBodyTransition_eq _ _ _ _ C C' hC' p p' hp.1 hp' hDom, hDom]
  exact (T.affineNormalizedBodyParent_recover_coordinates hT p' hp').symm

/-- The actual positive coordinate change is smooth in all gluing and body variables. -/
theorem affineNormalizedBodyTransition_contDiffOn_positiveOverlap (C C' : SewingPatch O q b n m)
    (hC : C ∈ affineNormalizedBodyAtlas O q b n m) (hC' : C' ∈ affineNormalizedBodyAtlas O q b n m) :
    ContDiffOn ℝ ∞ (affineNormalizedBodyTransition O q b n m C C') (affineNormalizedBodyPositiveOverlap C C') :=
  affineNormalizedBodyAtlas_forall
    (fun q b n m C' ↦ ∀ C ∈ affineNormalizedBodyAtlas O q b n m,
      ContDiffOn ℝ ∞ (affineNormalizedBodyTransition O q b n m C C') (affineNormalizedBodyPositiveOverlap C C'))
    positiveOverlap_contDiff_target q b n m C' hC' C hC

private theorem positiveOverlap_chart_map_eq (C C' : SewingPatch O q b n m)
    (hC' : C' ∈ affineNormalizedBodyAtlas O q b n m)
    (E F : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n))
    (hE : E.source = {p | SewingPositive p}) (hF : F.source = {p | SewingPositive p})
    (hED : ∀ p ∈ E.source, C.parentDomain p = (E p).val)
    (hFD : ∀ p ∈ F.source, C'.parentDomain p = (F p).val)
    {p : SewingParameters q b} (hp : p ∈ affineNormalizedBodyPositiveOverlap C C') :
    F.symm (E p) = affineNormalizedBodyTransition O q b n m C C' p := by
  obtain ⟨hP, r, hR, hDom⟩ := hp
  have hpE : p ∈ E.source := by rwa [hE]
  have hrF : r ∈ F.source := by rwa [hF]
  have hEq : E p = F r := Subtype.ext ((hED p hpE).symm.trans (hDom.trans (hFD r hrF)))
  rw [hEq, F.left_inv hrF, affineNormalizedBodyTransition_eq q b n m C C' hC' p r hP hR hDom]

/-- The positive transition is a homeomorphism between its two open overlap
sets, with the actual parameter map of the normalized atlas. -/
theorem affineNormalizedBodyPositiveOverlap_homeomorph (C C' : SewingPatch O q b n m)
    (hC : C ∈ affineNormalizedBodyAtlas O q b n m) (hC' : C' ∈ affineNormalizedBodyAtlas O q b n m) :
    ∃ e : OpenPartialHomeomorph (SewingParameters q b) (SewingParameters q b),
      e.source = affineNormalizedBodyPositiveOverlap C C' ∧
      e.target = affineNormalizedBodyPositiveOverlap C' C ∧
      EqOn e (affineNormalizedBodyTransition O q b n m C C') e.source ∧
      EqOn e.symm (affineNormalizedBodyTransition O q b n m C' C) e.target := by
  obtain ⟨_, E, hE, hE', _⟩ := affineNormalizedBodyAtlas_exactCoordinates O q b n m C hC
  obtain ⟨_, F, hF, hF', _⟩ := affineNormalizedBodyAtlas_exactCoordinates O q b n m C' hC'
  have hED := fun p hp ↦ (hE' p hp).2
  have hFD := fun p hp ↦ (hF' p hp).2
  let e := E.trans F.symm
  have hSource : e.source = affineNormalizedBodyPositiveOverlap C C' := by
    change (E.trans F.symm).source = _
    rw [OpenPartialHomeomorph.trans_source]
    exact (positiveOverlap_eq_inter C C' E F hE hF hED hFD).symm
  have hTarget : e.target = affineNormalizedBodyPositiveOverlap C' C := by
    change (E.trans F.symm).target = _
    rw [OpenPartialHomeomorph.trans_target]
    exact (positiveOverlap_eq_inter C' C F E hF hE hFD hED).symm
  refine ⟨e, hSource, hTarget, ?_, ?_⟩
  · intro p hp
    rw [hSource] at hp
    exact positiveOverlap_chart_map_eq C C' hC' E F hE hF hED hFD hp
  · intro p hp
    rw [hTarget] at hp
    exact positiveOverlap_chart_map_eq C' C hC F E hF hE hFD hED hp

/-- Patches from one common parent family have the identity transition
through every signed and partially sewn parameter. -/
theorem affineNormalizedBodyTransition_eq_id_of_sameParents (C C' : SewingPatch O q b n m)
    (hC' : C' ∈ affineNormalizedBodyAtlas O q b n m) (hPar : ∀ p, C.parentDomain p = C'.parentDomain p) :
    affineNormalizedBodyTransition O q b n m C C' = id := by
  funext p
  by_cases hp : SewingPositive p
  · exact affineNormalizedBodyTransition_eq q b n m C C' hC' p p hp hp (hPar p)
  · have h : ¬(SewingPositive p ∧ ∃ r, SewingPositive r ∧ C.parentDomain p = C'.parentDomain r) :=
      fun h ↦ hp h.1
    simp only [affineNormalizedBodyTransition, dite_eq_right h, id_eq]

end JainFirst.NativeInterface.V2
