module

public import JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
Starting from an input flag and repeatedly entering the first child input
reaches an external flag with the same preceding label. Its point is exactly
the original seam in any fully sewn parent.
-/

open Function Set
open scoped BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private def firstFlag (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) : T.InputFlag :=
  ⟨v, ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 v)⟩⟩

private theorem externalRecMeasure (hT : T.Valid) (x : T.InputFlag) (e : Fin T.edges)
    (hx : T.nodalInput e = x) : T.edges - e.succ.val < T.edges - x.1.val := by
  have he : T.parent e = x.1 := congrArg Sigma.fst hx
  have hlt := hT.2.1 e
  rw [he] at hlt
  change x.1.val < e.succ.val at hlt
  have hBound := e.isLt
  simp only [Fin.val_succ] at hlt ⊢
  omega

/-- The external input at the left endpoint of an expanded flag. -/
def leftmostExternal (T : DomainTree O) (hT : T.Valid) (x : T.InputFlag) : T.ExternalInput :=
  by classical exact if h : ∃ e, T.nodalInput e = x then
       T.leftmostExternal hT (T.firstFlag hT h.choose.succ)
     else ⟨x, fun ⟨e,he⟩ ↦ h ⟨e,he⟩⟩
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

/-- The preceding label is inherited from the selected parent's input flag. -/
theorem leftmostExternal_label (T : DomainTree O) (hT : T.Valid) (x : T.InputFlag) :
    (T.inputLabels (T.leftmostExternal hT x).val).1 = (T.inputLabels x).1 := by
  rw [leftmostExternal]
  split
  · rename_i h
    let e := h.choose
    have h₀ := leftmostExternal_label T hT (T.firstFlag hT e.succ)
    exact h₀.trans ((hT.2.2.2 e).1.symm.trans (congrArg (fun x ↦ (T.inputLabels x).1) h.choose_spec))
  · rfl
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

private def lastFlag (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) : T.InputFlag :=
  ⟨v, last (arity_pos hT v)⟩

/-- The external input at the right endpoint of an expanded flag. -/
def rightmostExternal (T : DomainTree O) (hT : T.Valid) (x : T.InputFlag) : T.ExternalInput :=
  by classical exact if h : ∃ e, T.nodalInput e = x then
       T.rightmostExternal hT (T.lastFlag hT h.choose.succ)
     else ⟨x, fun ⟨e,he⟩ ↦ h ⟨e,he⟩⟩
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

theorem rightmostExternal_label (T : DomainTree O) (hT : T.Valid) (x : T.InputFlag) :
    (T.inputLabels (T.rightmostExternal hT x).val).2 = (T.inputLabels x).2 := by
  rw [rightmostExternal]
  split
  · rename_i h
    let e := h.choose
    have h₀ := rightmostExternal_label T hT (T.lastFlag hT e.succ)
    have hi : (last (arity_pos hT e.succ)).succ = Fin.last (T.arity e.succ) := by
      apply Fin.ext
      change T.arity e.succ - 1 + 1 = T.arity e.succ
      have hAr := hT.1 e.succ
      omega
    have h₁ : (T.inputLabels (T.lastFlag hT e.succ)).2 =
        T.labels e.succ (Fin.last (T.arity e.succ)) := congrArg (T.labels e.succ) hi
    exact h₀.trans (h₁.trans ((hT.2.2.2 e).2.symm.trans
      (congrArg (fun x ↦ (T.inputLabels x).2) h.choose_spec)))
  · rfl
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

private theorem firstFlag_point (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (q : SewingParameters T.edges b) (hq : SewingPositive q) (e : Fin T.edges) :
    let G := (T.affineContract hT q (fun e ↦ (hq e).le)).gauge
    (G e.succ).toFun (T.inputPoint (T.firstFlag hT e.succ)) =
      (G (T.parent e)).toFun (T.inputPoint (T.nodalInput e)) := by
  let c := T.firstFiniteCoordinate hT e.succ
  have H := affineContract_edgeCoordinate T hT q (fun f ↦ (hq f).le) e (hq e) c
  have h : T.edgeCoordinate hT q.1 e c = T.edgeAnchor e := by
    simp [edgeCoordinate, c]
  rw [h] at H
  change ((T.affineContract hT q (fun f ↦ (hq f).le)).gauge e.succ).toFun
    ((outputFrame (T.domain e.succ)).invFun
      (realBoundaryPoint (finiteCoordinate (T.domain e.succ) (T.firstFlag hT e.succ).2))) =
      ((T.affineContract hT q (fun f ↦ (hq f).le)).gauge (T.parent e)).toFun
        ((outputFrame (T.domain (T.parent e))).invFun
          (realBoundaryPoint (finiteCoordinate (T.domain (T.parent e)) (T.slot e)))) at H
  rw [outputFrame_inv_input, outputFrame_inv_input] at H
  exact H

theorem affineContract_leftmostExternal_point (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (q : SewingParameters T.edges b) (hq : SewingPositive q) (x : T.InputFlag) :
    ((T.affineContract hT q (fun e ↦ (hq e).le)).gauge (T.leftmostExternal hT x).val.1).toFun
      (T.inputPoint (T.leftmostExternal hT x).val) =
    ((T.affineContract hT q (fun e ↦ (hq e).le)).gauge x.1).toFun (T.inputPoint x) := by
  let G := (T.affineContract hT q (fun f ↦ (hq f).le)).gauge
  let f (x : T.InputFlag) := (G x.1).toFun (T.inputPoint x)
  change f (T.leftmostExternal hT x).val = f x
  by_cases h : ∃ e, T.nodalInput e = x
  · rw [leftmostExternal, dite_eq_left h]
    let e := h.choose
    have h₀ := affineContract_leftmostExternal_point T hT q hq (T.firstFlag hT e.succ)
    exact h₀.trans ((firstFlag_point T hT q hq e).trans (congrArg f h.choose_spec))
  · rw [leftmostExternal, dite_eq_right h]
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

/-- A flag expands from its original mark to this right endpoint. -/
def flagRightCoordinate (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ) (x : T.InputFlag) : ℝ :=
  finiteCoordinate (T.domain x.1) x.2 + by
    classical
    exact if h : ∃ e, T.nodalInput e = x then
      T.edgeDilation hT q h.choose * T.assembledWidth hT q h.choose.succ
    else 0

private theorem lastFlagRightCoordinate (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (v : Fin (T.edges + 1)) :
    T.flagRightCoordinate hT q (T.lastFlag hT v) =
      T.firstFiniteCoordinate hT v + T.assembledWidth hT q v := by
  classical
  let x := T.lastFlag hT v
  let c := finiteCoordinate (T.domain v) x.2
  let S (e : Fin T.edges) := if T.parent e = v ∧ T.lastInput e then
    (2 * oneNodeScale (q e)) * T.assembledWidth hT q e.succ /
      (1 + T.assembledWidth hT q e.succ) else 0
  have hW : T.assembledWidth hT q v = c - T.firstFiniteCoordinate hT v + ∑ e, S e := by
    rw [assembledWidth]
    simp only [dite_eq_ite]
    rfl
  have hSlot : x.2.val + 1 = T.arity v := by
    change T.arity v - 1 + 1 = T.arity v
    have h := hT.1 v
    omega
  have hIff (e : Fin T.edges) : T.parent e = v ∧ T.lastInput e ↔ T.nodalInput e = x := by
    constructor
    · rintro ⟨he,hj⟩
      apply dependentFin_ext T.arity he
      change (T.slot e).val + 1 = T.arity (T.parent e) at hj
      change (T.slot e).val = x.2.val
      have hAr := congrArg T.arity he
      omega
    · intro he
      have h₁ : T.parent e = v := congrArg Sigma.fst he
      have h₂ : (T.slot e).val = x.2.val := congrArg (fun y : T.InputFlag ↦ y.2.val) he
      refine ⟨h₁, ?_⟩
      change (T.slot e).val + 1 = T.arity (T.parent e)
      exact (congrArg (·+1) h₂).trans (hSlot.trans (congrArg T.arity h₁).symm)
  rw [hW, flagRightCoordinate]
  split
  · rename_i h
    let e := h.choose
    have he := (hIff e).2 h.choose_spec
    have hS : ∑ f, S f = S e := by
      apply Finset.sum_eq_single e
      · intro f _ hf
        refine ite_eq_right (fun hF ↦ hf (nodalInput_injective hT (((hIff f).1 hF).trans h.choose_spec.symm)))
      · exact fun h ↦ (h (Finset.mem_univ e)).elim
    have hGap : inputGap (T.domain (T.parent e)) (T.slot e) = 1 := by
      have hLast : (T.slot e).val + 1 = T.arity (T.parent e) := he.2
      unfold inputGap nextGap
      rw [dite_eq_right (not_lt_of_ge (le_of_eq hLast.symm))]
    have hSe : S e = (2 * oneNodeScale (q e)) * T.assembledWidth hT q e.succ /
        (1 + T.assembledWidth hT q e.succ) := ite_eq_left he
    rw [hS, hSe]
    change c + T.edgeDilation hT q e * T.assembledWidth hT q e.succ = _
    unfold edgeDilation
    rw [hGap]
    ring
  · rename_i h
    have hS : ∑ f, S f = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      exact ite_eq_right (fun hf ↦ h ⟨f,(hIff f).1 hf⟩)
    rw [hS]
    change c + 0 = T.firstFiniteCoordinate hT v + (c - T.firstFiniteCoordinate hT v + 0)
    ring

/-- The coordinate of an original input flag in the fully expanded root. -/
abbrev absoluteFlagCoordinate (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (x : T.InputFlag) : ℝ :=
  T.absoluteCoordinate hT q x.1 (finiteCoordinate (T.domain x.1) x.2)

theorem leftmostExternal_absoluteCoordinate (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (x : T.InputFlag) :
    absoluteFlagCoordinate T hT q (T.leftmostExternal hT x).val = absoluteFlagCoordinate T hT q x := by
  by_cases h : ∃ e, T.nodalInput e = x
  · rw [leftmostExternal, dite_eq_left h]
    let e := h.choose
    let c := T.firstFiniteCoordinate hT e.succ
    have h₀ := leftmostExternal_absoluteCoordinate T hT q (T.firstFlag hT e.succ)
    have h₁ := absoluteCoordinate_child T hT q e c
    have H : T.edgeCoordinate hT q e c = T.edgeAnchor e := by simp [edgeCoordinate, c]
    rw [H] at h₁
    exact h₀.trans (h₁.trans (congrArg (absoluteFlagCoordinate T hT q) h.choose_spec))
  · rw [leftmostExternal, dite_eq_right h]
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

theorem rightmostExternal_absoluteCoordinate (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (x : T.InputFlag) :
    absoluteFlagCoordinate T hT q (T.rightmostExternal hT x).val =
      T.absoluteCoordinate hT q x.1 (T.flagRightCoordinate hT q x) := by
  by_cases h : ∃ e, T.nodalInput e = x
  · rw [rightmostExternal, flagRightCoordinate, dite_eq_left h, dite_eq_left h]
    let e := h.choose
    have h₀ := rightmostExternal_absoluteCoordinate T hT q (T.lastFlag hT e.succ)
    rw [lastFlagRightCoordinate] at h₀
    have h₁ := absoluteCoordinate_child T hT q e
      (T.firstFiniteCoordinate hT e.succ + T.assembledWidth hT q e.succ)
    have H : T.edgeCoordinate hT q e
        (T.firstFiniteCoordinate hT e.succ + T.assembledWidth hT q e.succ) =
        T.edgeAnchor e + T.edgeDilation hT q e * T.assembledWidth hT q e.succ := by
      unfold edgeCoordinate
      ring
    rw [H] at h₁
    exact h₀.trans (h₁.trans (congrArg (fun x : T.InputFlag ↦
      T.absoluteCoordinate hT q x.1 (finiteCoordinate (T.domain x.1) x.2 +
        T.edgeDilation hT q e * T.assembledWidth hT q e.succ)) h.choose_spec))
  · rw [rightmostExternal, flagRightCoordinate, dite_eq_right h, dite_eq_right h, add_zero]
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

theorem affineContract_rightmostExternal_point (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (q : SewingParameters T.edges b) (hq : SewingPositive q) (x : T.InputFlag) :
    let G := (T.affineContract hT q (fun e ↦ (hq e).le)).gauge
    let y := (T.rightmostExternal hT x).val
    (G y.1).toFun (T.inputPoint y) = (G x.1).toFun
      ((outputFrame (T.domain x.1)).invFun (realBoundaryPoint (T.flagRightCoordinate hT q.1 x))) := by
  let A := T.affineContract hT q (fun e ↦ (hq e).le)
  let R := outputFrame (A.contraction.tree.domain 0)
  let y := (T.rightmostExternal hT x).val
  let L := outputFrame (T.domain x.1)
  let c := T.flagRightCoordinate hT q.1 x
  have hY : T.inputPoint y ∈ closedDisc := Metric.sphere_subset_closedBall ((T.domain y.1).puncture_mem_discBoundary _)
  have hX := L.mapsTo_closed_inv (realBoundaryPoint_closed c)
  have H₁ := affinePath_framedGauge_real T hT q hq y.1 (finiteCoordinate (T.domain y.1) y.2)
  have H₂ := affinePath_framedGauge_real T hT q hq x.1 c
  rw [outputFrame_inv_input] at H₁
  change R.toFun ((A.gauge y.1).toFun (T.inputPoint y)) =
    realBoundaryPoint (T.absoluteCoordinate hT q.1 y.1 (finiteCoordinate (T.domain y.1) y.2)) at H₁
  change R.toFun ((A.gauge x.1).toFun (L.invFun (realBoundaryPoint c))) =
    realBoundaryPoint (T.absoluteCoordinate hT q.1 x.1 c) at H₂
  have H := congrArg realBoundaryPoint (T.rightmostExternal_absoluteCoordinate hT q.1 x)
  exact R.inverse.1.injOn ((A.gauge y.1).mapsTo_closed hY) ((A.gauge x.1).mapsTo_closed hX)
    (H₁.trans (H.trans H₂.symm))

end JainFirst.NativeInterface.V2.DomainTree

