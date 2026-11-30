module

public import JainFirst.NativeInterface.V2.AffineTreeMarginCuts
public import JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.NativeInterface.V2.AffineTreeMarginCuts
import all JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! The recursive strict margin cuts are relatively open on every fixed
original punctured component, including partially sewn parameters. -/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

theorem singleAffineMarginCutFamily_openRegions (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : (T.singleAffineMarginCutFamily hT a r hr hr').OpenRegions := by
  intro v
  by_cases hv : v = T.parent a
  · subst v
    rw [singleAffineMarginCutFamily_region_parent]
    let d := T.domain (T.parent a)
    let s := T.slot a
    have h : {z : d.surface | z.val ∈ parentCutWithMargin d s r} =
        {z : d.surface | innerRadiusWithMargin d s r < ‖rootOffset d s r ((outputFrame d).toFun z.val)‖} := by
      ext z
      exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨z.property, hz⟩⟩
    change IsOpen {z : d.surface | z.val ∈ parentCutWithMargin d s r}
    rw [h]
    exact isOpen_lt continuous_const (affineRadius_continuous d d s r (outputFrame d) (outputFrame_output d))
  · change IsOpen {z : (T.domain v).surface | z.val ∈ singleMarginRegion T hT a r hr hr' v}
    rw [singleMarginRegion_nonparent T hT a r hr hr' v hv]
    exact singleAffineCutFamily_openRegions T hT a r hr hr' v

private theorem affineBoundedMarginCuts_openRegions (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    (affineBoundedMarginCuts fuel T hT p hp hF).OpenRegions := by
  induction fuel generalizing T with
  | zero =>
    rw [affineBoundedMarginCuts]
    exact identityCutFamily_openRegions T hT _ _
  | succ fuel ih =>
    classical
    intro v
    by_cases hall : ∀ e, p e = 0
    · let A := affineIdentity T hT {e | p e = 0} hall
      let D := identityCutFamily T hT {e | p e = 0} hall
      have hA : affineBounded (fuel + 1) T hT p hp hF = A := by
        simp only [affineBounded, dite_eq_left hall, A]
      have hD : HEq (affineBoundedMarginCuts (fuel + 1) T hT p hp hF) D := by
        simp only [affineBoundedMarginCuts, dite_eq_left hall, D]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      rw [region_eq_of_heq hA hD v]
      exact identityCutFamily_openRegions T hT _ hall v
    · let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have ha : p a ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem sewn hn)).2
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (lt_of_le_of_ne (hp a) ha.symm)
      have hr' : r < 1 / 4 := oneNodeScale_lt _
      let A := singleAt T hT a r hr hr'
      have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he hEq ↦ ha (hEq ▸ he)
      let q (e : Fin A.contraction.tree.edges) := p (A.contraction.retained e).val
      have hq (e : Fin A.contraction.tree.edges) : 0 ≤ q e := hp _
      have hFuel : A.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := affineBounded fuel A.contraction.tree A.contraction.valid q hq hFuel
      let C := T.singleAffineMarginCutFamily hT a r hr hr'
      let D := affineBoundedMarginCuts fuel A.contraction.tree A.contraction.valid q hq hFuel
      have hA : affineBounded (fuel + 1) T hT p hp hF = A.trans hsub B := by
        rw [affineBounded, dite_eq_right hall]
      have hCD : HEq (affineBoundedMarginCuts (fuel + 1) T hT p hp hF) (C.trans hsub D) := by
        simp only [affineBoundedMarginCuts, dite_eq_right hall]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      rw [region_eq_of_heq hA hCD v]
      have hC : C.OpenRegions := singleAffineMarginCutFamily_openRegions T hT a r hr hr'
      have hD : D.OpenRegions := ih A.contraction.tree A.contraction.valid q hq hFuel
      exact C.trans_openRegions hsub D hC hD v

theorem affineMarginCutFamily_openRegions (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) : (T.affineMarginCutFamily hT p hp).OpenRegions :=
  affineBoundedMarginCuts_openRegions T.edges T hT p.1 hp le_rfl

end JainFirst.NativeInterface.V2.DomainTree
