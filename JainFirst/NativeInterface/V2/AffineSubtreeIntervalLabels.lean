module

public import JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineExternalIntervals
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.SingleComponentTreeLabels
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence

/-! A sewn child subtree is an exact ordered interval of external inputs.
Its two adjoining parent labels are the original nodal pair. -/

open Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

private theorem leftmostExternal_nodal_child (e : Fin T.edges) :
    T.leftmostExternal hT (T.nodalInput e) = T.leftmostExternal hT (T.firstFlag hT e.succ) := by
  classical
  have h : ∃ f, T.nodalInput f = T.nodalInput e := ⟨e,rfl⟩
  rw [leftmostExternal,dite_eq_left h,show h.choose = e from nodalInput_injective hT h.choose_spec]

private theorem rightmostExternal_nodal_child (e : Fin T.edges) :
    T.rightmostExternal hT (T.nodalInput e) = T.rightmostExternal hT (T.lastFlag hT e.succ) := by
  classical
  have h : ∃ f, T.nodalInput f = T.nodalInput e := ⟨e,rfl⟩
  rw [rightmostExternal,dite_eq_left h,show h.choose = e from nodalInput_injective hT h.choose_spec]

theorem recoveryFlagIndex_nodalInput (e : Fin T.edges) :
    T.recoveryFlagIndex hT (T.nodalInput e) = T.recoveryFirstIndex hT e.succ := by
  unfold recoveryFirstIndex recoveryFlagIndex
  rw [T.leftmostExternal_nodal_child hT e]

theorem recoveryFlagIndex_external (x : T.ExternalInput) :
    T.recoveryFlagIndex hT x.val = T.recoveryExternalIndex hT x := by
  have h : ¬ ∃ e, T.nodalInput e = x.val := x.property
  unfold recoveryFlagIndex
  rw [leftmostExternal,dite_eq_right h]

private theorem rightmostExternal_descends (x : T.InputFlag) :
    Nonempty (T.DownPath x.1 (T.rightmostExternal hT x).val.1) := by
  rw [rightmostExternal]
  split
  · rename_i h
    let e := h.choose
    obtain ⟨P⟩ := rightmostExternal_descends (T.lastFlag hT e.succ)
    exact ⟨.cons e (congrArg Sigma.fst h.choose_spec) P⟩
  · exact ⟨.nil x.1⟩
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

/-- The interval of full parent input indices consists exactly of the
external flags descended from the indicated vertex. -/
theorem recoveryExternalIndex_mem_widthInterval_iff
    (v : Fin (T.edges+1)) (x : T.ExternalInput) :
    T.recoveryExternalIndex hT x ∈ T.recoveryWidthInterval hT v ↔
      Nonempty (T.DownPath v x.val.1) := by
  constructor
  · intro h
    obtain ⟨L⟩ := leftmostExternal_descends T hT (T.firstFlag hT v)
    obtain ⟨R⟩ := T.rightmostExternal_descends hT (T.lastFlag hT v)
    exact T.external_input_between_descends hT v _ x _ L R h.1 h.2
  · rintro ⟨P⟩
    exact T.recoveryExternalIndex_mem_widthInterval hT v x P

namespace DownPath

variable {T : DomainTree O} {a v : Fin (T.edges+1)}

/-- The exact descendant path through moving bodies has the same
vertices and slots on the original tree. -/
def ofWithDomains {d : ∀ v, Domain (T.arity v)} (P : (T.withComponentDomains d).DownPath a v) :
    T.DownPath a v := by
  cases T with
  | mk edges arity domain labels parent slot => exact P.withDomains domain

end DownPath

theorem affineParentLabels_externalPair (b : ℕ) (x : T.ExternalInput) :
    let i := T.recoveryExternalIndex hT x
    let X := T.affineParentLabels hT b
    (X i.castSucc,X i.succ) = T.inputLabels x.val := by
  have h := T.affineParentExternalIndex_labels hT
    (T.unitSewingParameter b) (T.unitSewingParameter_positive b) x
  rw [ComponentBlockLayout.affineParentExternalIndex_unit_recovery T hT b] at h
  exact h

/-- The exact parent labels adjacent to the entire child interval are
its original ordered outgoing pair. -/
theorem affineParentLabels_childInterval_pair (b : ℕ) (e : Fin T.edges) :
    let X := T.affineParentLabels hT b
    (X (T.recoveryFirstIndex hT e.succ).castSucc,X (T.recoveryWidthIndex hT e.succ).succ) =
      T.outputLabels e.succ := by
  have hL := T.leftmostExternal_label hT (T.nodalInput e)
  have hR := T.rightmostExternal_label hT (T.nodalInput e)
  rw [T.leftmostExternal_nodal_child hT e] at hL
  rw [T.rightmostExternal_nodal_child hT e] at hR
  rw [← nodalInput_labels hT e]
  refine Prod.ext ?_ ?_
  · exact (congrArg Prod.fst (T.affineParentLabels_externalPair hT b (T.leftmostExternal hT (T.firstFlag hT e.succ)))).trans hL
  · exact (congrArg Prod.snd (T.affineParentLabels_externalPair hT b (T.rightmostExternal hT (T.lastFlag hT e.succ)))).trans hR

end JainFirst.NativeInterface.V2.DomainTree
