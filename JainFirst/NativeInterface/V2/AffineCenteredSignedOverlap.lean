module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
import all JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
import all JainFirst.NativeInterface.V2.AffineSewingCornerGraph
import all JainFirst.NativeInterface.V2.AffineCenteredCornerOverlap
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineCornerTransitionHomeomorph
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.Coherence

/-! The exact chart transitions have smooth ambient extensions on
signed neighborhoods of their shared nonnegative coordinates. -/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.AffineCenteredChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {O : Type} {n : ℕ} {X : Fin (n+1) → O}

/-- A common chart point admits the real signed overlap transition on an
ambient open neighborhood, matching the quotient at every cone point there. -/
theorem signedTransitionAt (A B : AffineCenteredChart X) (p : A.ParameterCone) (q : B.ParameterCone)
    (h : A.intoCornerSpace p = B.intoCornerSpace q) :
    ∃ (f : SewingParameters A.tree.edges A.tree.bodyCount → SewingParameters B.tree.edges B.tree.bodyCount)
      (W : Set (SewingParameters A.tree.edges A.tree.bodyCount)),
      IsOpen W ∧ p.val ∈ W ∧ ContDiffOn ℝ ∞ f W ∧ f p.val = q.val ∧
        ∀ r : A.ParameterCone, r.val ∈ W →
          ∃ s : B.ParameterCone, s.val = f r.val ∧ A.intoCornerSpace r = B.intoCornerSpace s := by
  let C : AffineChartPair O := ⟨A.tree,B.tree,A.valid,B.valid,A.arity_eq.trans B.arity_eq.symm⟩
  let P := affineCenteredCornerFamily O
  let F := P.reparam A.tree A.valid
  let G := P.reparam B.tree B.valid
  let W := C.reparamSignedOverlap F G
  have hr := (affineCenteredCornerProj_eq_iff X ⟨A,p⟩ ⟨B,q⟩).mp h
  obtain ⟨hp,hq⟩ := P.sharedParentLimit_overlap C A.vertex B.vertex p.val q.val hr
  have hP : p.val ∈ W := ⟨hp.1.2,hp.2⟩
  have hW : IsOpen W := C.isOpen_reparamSignedOverlap F G
  have hForward : ContDiffOn ℝ ∞ (C.transition ∘ F.chart) W :=
    C.contDiffOn_transition.comp F.forward_smooth.contDiffOn (fun _ hw ↦ hw.1.1)
  have hSmooth : ContDiffOn ℝ ∞ (C.reparamTransition F G) W :=
    G.inverse_smooth.comp hForward (fun _ hw ↦ hw.2)
  refine ⟨C.reparamTransition F G,W,hW,hP,hSmooth,hq,?_⟩
  intro r hR
  have hrO : r.val ∈ C.reparamOverlap F G := ⟨⟨(F.nonnegative_iff r.val).2 r.property,hR.1⟩,hR.2⟩
  have hTarget := (C.reparamTransition_maps_and_inverse F G r.val hrO).1
  refine ⟨⟨C.reparamTransition F G r.val,C.symm.reparamOverlap_nonnegative G F hTarget⟩,rfl,?_⟩
  apply (affineCenteredCornerProj_eq_iff X _ _).mpr
  exact sharedLimit_of_reparamOverlap C A.vertex B.vertex r.val hrO

end JainFirst.NativeInterface.V2.AffineCenteredChart
