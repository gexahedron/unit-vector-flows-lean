module

public import JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
Positive overlaps between actual normalized affine patches. The target
parameters are unique and the component transition is the actual relative
disc automorphism.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineNormalizedBodyAtlas_parent_injOn (q b n m : ℕ) (C : SewingPatch O q b n m)
    (hC : C ∈ affineNormalizedBodyAtlas O q b n m) :
    InjOn C.parentDomain {p | SewingPositive p} := by
  refine affineNormalizedBodyAtlas_forall (fun _ _ _ _ C ↦ InjOn C.parentDomain {p | SewingPositive p}) ?_ q b n m C hC
  intro T hT v p hp q hq h
  exact T.affineNormalizedBodyParent_injOn_positive hT hp hq (Subtype.ext h)

/-- Read the unique positive parameters of the target patch whenever its
normalized parent contains this source parameter. -/
def affineNormalizedBodyTransition (O : Type) (q b n m : ℕ) (C C' : SewingPatch O q b n m)
    (p : SewingParameters q b) : SewingParameters q b := by
  classical
  exact if h : SewingPositive p ∧ ∃ p', SewingPositive p' ∧ C.parentDomain p = C'.parentDomain p'
    then h.2.choose else p

theorem affineNormalizedBodyTransition_eq (q b n m : ℕ) (C C' : SewingPatch O q b n m)
    (hC' : C' ∈ affineNormalizedBodyAtlas O q b n m)
    (p p' : SewingParameters q b) (hp : SewingPositive p) (hp' : SewingPositive p') (h : C.parentDomain p = C'.parentDomain p') :
    affineNormalizedBodyTransition O q b n m C C' p = p' := by
  let hEx : SewingPositive p ∧ ∃ s, SewingPositive s ∧ C.parentDomain p = C'.parentDomain s := ⟨hp, p', hp', h⟩
  unfold affineNormalizedBodyTransition
  rw [dite_eq_left hEx]
  exact affineNormalizedBodyAtlas_parent_injOn q b n m C' hC' hEx.2.choose_spec.1 hp'
    (hEx.2.choose_spec.2.symm.trans h)

/-- The normalized moving atlas satisfies the actual positive patch
overlap equality with the relative contraction gauges. -/
theorem affineNormalizedBodyAtlas_overlap (O : Type) :
    PlumbingOverlapRealization (affineNormalizedBodyAtlas O) (affineNormalizedBodyTransition O) := by
  intro q b n m C C' hC hC' p p' hp hp' hParent
  refine ⟨affineNormalizedBodyTransition_eq q b n m C C' hC' p p' hp hp' hParent, ?_⟩
  have H := affineNormalizedBodyAtlas_realization O
  obtain ⟨g, hg⟩ := (H.2.2.2 q b n m C hC).2.2.2.2 p hp
  obtain ⟨g', hg'⟩ := (H.2.2.2 q b n m C' hC').2.2.2.2 p' hp'
  let f := g.trans g'.symm
  refine ⟨f, fun z hz hz' ↦ ?_⟩
  have hzS : z ∈ (C.componentDomain p).surface := (H.2.1 q b n m C hC p hp).2.2.1 hz
  have hy := g.mapsTo_closed hzS.1
  calc
    C.embed p z = g.toFun z := hg hz
    _ = g'.toFun (f.toFun z) := (g'.inverse.2 hy).symm
    _ = C'.embed p' (f.toFun z) := (hg' hz').symm

end JainFirst.NativeInterface.V2
