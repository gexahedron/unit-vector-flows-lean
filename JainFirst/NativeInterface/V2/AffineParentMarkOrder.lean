module

public import JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Preorder.Finite

/-!
An external input has the same index in every fully sewn parent. Its real
coordinate varies continuously in the positive orthant, and two distinct
inputs never have the same coordinate. Its two labels are the original pair.
-/

open Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private theorem zeroEdges_vertex_eq (U : DomainTree O) (he : U.edges = 0) (v : Fin (U.edges + 1)) :
    v = 0 := Fin.ext (by have := v.isLt; omega)

private theorem zeroEdges_external (U : DomainTree O) (he : U.edges = 0) (x : U.InputFlag) :
    x ∉ range U.nodalInput := by
  rintro ⟨e,_⟩
  have := e.isLt
  omega

private def zeroEdges_inputEquiv (U : DomainTree O) (he : U.edges = 0) :
    U.InputFlag ≃ Fin (U.arity 0) where
  toFun x := Fin.cast (congrArg U.arity (zeroEdges_vertex_eq U he x.1)) x.2
  invFun i := ⟨0,i⟩
  left_inv x := dependentFin_ext U.arity (zeroEdges_vertex_eq U he x.1).symm rfl
  right_inv _ := rfl

/-- The actual position of each external input in the fully sewn parent. -/
def affineParentExternalIndex (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) : T.ExternalInput ≃ Fin T.sewnArity :=
  let A := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction
  let he := affineContract_positive_edges T hT p hp
  A.externalInputs.trans ((Equiv.subtypeUnivEquiv (zeroEdges_external A.tree he)).trans
    ((zeroEdges_inputEquiv A.tree he).trans (finCongr (affineContract_positive_root_arity T hT p hp))))

private theorem punctureTransport_label {n m : ℕ} (h : n = m) {X : Fin (n + 1) → O}
    {Y : Fin (m + 1) → O} (H : HEq X Y) {i : Fin (n + 1)} {j : Fin (m + 1)}
    (hi : i.val = j.val) : X i = Y j := by
  subst m
  rw [eq_of_heq H, Fin.ext hi]

/-- The exact parent marker of an external input is its original point
transported by the actual affine gauge. -/
theorem affineParentExternalIndex_puncture (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.ExternalInput) :
    let A := T.affineContract hT p (fun e ↦ (hp e).le)
    (T.affineParentDomain hT p hp).puncture (T.affineParentExternalIndex hT p hp x).succ =
      (A.gauge x.val.1).toFun (T.inputPoint x.val) := by
  let A := T.affineContract hT p (fun e ↦ (hp e).le)
  let U := A.contraction.tree
  let y := (A.contraction.externalInputs x).val
  have hV : y.1 = 0 := zeroEdges_vertex_eq U (affineContract_positive_edges T hT p hp) y.1
  have hA : U.arity y.1 = T.sewnArity :=
    (congrArg U.arity hV).trans (affineContract_positive_root_arity T hT p hp)
  have hD : HEq (U.domain y.1) (T.affineParentDomain hT p hp) :=
    (dependent_apply_heq U.domain hV).trans (affineParentDomain_heq T hT p hp)
  exact (TwoEdgeCorner.puncture_eq_of_heq_domains hA hD (i := y.2.succ) (j :=
    (T.affineParentExternalIndex hT p hp x).succ) rfl).symm.trans
      (A.inputPoint_eq (EdgeSetContraction.externalAsKept T _ x).val).symm

/-- The adjacent parent side labels at an external input are its original pair. -/
theorem affineParentExternalIndex_labels (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.ExternalInput) :
    let i := T.affineParentExternalIndex hT p hp x
    ((T.affineParentLabels hT b) i.castSucc, (T.affineParentLabels hT b) i.succ) =
      T.inputLabels x.val := by
  let A := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction
  let U := A.tree
  let y := (A.externalInputs x).val
  have hV : y.1 = 0 := zeroEdges_vertex_eq U (affineContract_positive_edges T hT p hp) y.1
  have hA : U.arity y.1 = T.sewnArity :=
    (congrArg U.arity hV).trans (affineContract_positive_root_arity T hT p hp)
  have hX : HEq (U.labels y.1) (T.affineParentLabels hT b) := by
    rw [affineParentLabels_eq T hT p hp]
    exact (dependent_apply_heq U.labels hV).trans (affineParentLabelsAt_heq T hT p hp)
  have h := A.externalInput_labels x
  change (_,_) = _
  refine (Prod.ext ?_ ?_).trans h
  · exact (punctureTransport_label hA hX (i := y.2.castSucc) (j :=
      (T.affineParentExternalIndex hT p hp x).castSucc) rfl).symm
  · exact (punctureTransport_label hA hX (i := y.2.succ) (j :=
      (T.affineParentExternalIndex hT p hp x).succ) rfl).symm

/-- The real coordinate of an original external flag in the full parent frame. -/
def affineExternalCoordinate (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (x : T.ExternalInput) : ℝ :=
  let P := T.affinePathCoefficients hT q x.val.1
  P.1 * finiteCoordinate (T.domain x.val.1) x.val.2 + P.2

theorem affineExternalCoordinate_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.ExternalInput) :
    T.affineExternalCoordinate hT p.1 x =
      finiteCoordinate (T.affineParentDomain hT p hp) (T.affineParentExternalIndex hT p hp x) := by
  let A := T.affineContract hT p (fun e ↦ (hp e).le)
  let U := A.contraction.tree
  let d := T.affineParentDomain hT p hp
  let j := T.affineParentExternalIndex hT p hp x
  let L := outputFrame (T.domain x.val.1)
  let R := outputFrame (U.domain 0)
  have hA := affineContract_positive_root_arity T hT p hp
  have hD := affineParentDomain_heq T hT p hp
  have H := affinePath_framedGauge_real T hT p hp x.val.1 (finiteCoordinate (T.domain x.val.1) x.val.2)
  change R.toFun ((A.gauge x.val.1).toFun (L.invFun (realBoundaryPoint (finiteCoordinate (T.domain x.val.1) x.val.2)))) =
    realBoundaryPoint (T.affineExternalCoordinate hT p.1 x) at H
  rw [outputFrame_inv_input] at H
  change R.toFun ((A.gauge x.val.1).toFun (T.inputPoint x.val)) = _ at H
  rw [← affineParentExternalIndex_puncture T hT p hp x] at H
  have he : R.toFun = (outputFrame d).toFun := by
    funext z
    change (outputFrame (U.domain 0)).toFun z = (outputFrame d).toFun z
    rw [outputFrame_toFun_eq, outputFrame_toFun_eq,
      TwoEdgeCorner.puncture_eq_of_heq_domains hA hD (i := 0) (j := 0) rfl]
  rw [he, outputFrame_input d j] at H
  exact realBoundaryPoint_injective H.symm

private theorem affineExternalCoordinate_injective (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 < q e) : Injective (T.affineExternalCoordinate hT q) := by
  let p : SewingParameters T.edges 0 := (q, fun _ ↦ 0)
  intro x y h
  change T.affineExternalCoordinate hT p.1 x = T.affineExternalCoordinate hT p.1 y at h
  rw [affineExternalCoordinate_eq T hT p hq, affineExternalCoordinate_eq T hT p hq] at h
  exact (T.affineParentExternalIndex hT p hq).injective
    ((coordinate_strictMono (T.affineParentDomain hT p hq)).injective h)

private theorem affineExternalCoordinate_continuousAt (T : DomainTree O) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e) (x : T.ExternalInput) :
    ContinuousAt (fun p ↦ T.affineExternalCoordinate hT p x) q := by
  have h := (affinePathCoefficients_contDiffAt T hT q hq x.val.1).continuousAt
  exact (h.fst.mul continuousAt_const).add h.snd

private theorem affineExternalCoordinate_lt (T : DomainTree O) (hT : T.Valid)
    (q r : Fin T.edges → ℝ) (hq : ∀ e, 0 < q e) (hr : ∀ e, 0 < r e)
    (x y : T.ExternalInput) (hxy : T.affineExternalCoordinate hT q x < T.affineExternalCoordinate hT q y) :
    T.affineExternalCoordinate hT r x < T.affineExternalCoordinate hT r y := by
  let P (t : ℝ) (e : Fin T.edges) : ℝ := (1-t) * q e + t * r e
  let f (t : ℝ) : ℝ := T.affineExternalCoordinate hT (P t) y - T.affineExternalCoordinate hT (P t) x
  have hP (t : ℝ) (ht : t ∈ Icc 0 1) (e : Fin T.edges) : 0 < P t e := by
    obtain ⟨h₀,h₁⟩ := ht
    by_cases ht1 : t = 1
    · simpa [P, ht1] using hr e
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne h₁ ht1)) (hq e))
        (mul_nonneg h₀ (hr e).le)
  have hc : Continuous P := continuous_pi fun _ ↦ by unfold P; fun_prop
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have hC (z : T.ExternalInput) := affineExternalCoordinate_continuousAt T hT (P t)
      (fun e ↦ (hP t ht e).le) z
    exact (((hC y).comp hc.continuousAt).sub ((hC x).comp hc.continuousAt)).continuousWithinAt
  have hx : x ≠ y := fun he ↦ hxy.ne (congrArg _ he)
  by_contra h
  have h₀ : 0 ≤ f 0 := by
    have hP₀ : P 0 = q := by funext e; simp [P]
    simpa only [f, hP₀, sub_nonneg] using hxy.le
  have h₁ : f 1 ≤ 0 := by
    have hP₁ : P 1 = r := by funext e; simp [P]
    simpa only [f, hP₁, sub_nonpos] using le_of_not_gt h
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf ⟨h₁, h₀⟩
  exact hx ((affineExternalCoordinate_injective T hT (P t) (hP t ht))
    (Eq.symm (sub_eq_zero.mp hft)))

/-- Positive parameters carry every external flag at exactly the same ordered index. -/
theorem affineParentExternalIndex_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : SewingPositive p) (hq : SewingPositive q) :
    T.affineParentExternalIndex hT p hp = T.affineParentExternalIndex hT q hq := by
  let P := T.affineParentExternalIndex hT p hp
  let Q := T.affineParentExternalIndex hT q hq
  have h : StrictMono (Q ∘ P.symm) := by
    intro i j hij
    have H := (coordinate_strictMono (T.affineParentDomain hT p hp)) hij
    have H' : T.affineExternalCoordinate hT p.1 (P.symm i) < T.affineExternalCoordinate hT p.1 (P.symm j) := by
      simp only [affineExternalCoordinate_eq T hT p hp, ← show P = T.affineParentExternalIndex hT p hp from rfl,
        Equiv.apply_symm_apply]
      exact H
    have K := affineExternalCoordinate_lt T hT p.1 q.1 hp hq _ _ H'
    rw [affineExternalCoordinate_eq T hT q hq, affineExternalCoordinate_eq T hT q hq] at K
    exact (coordinate_strictMono (T.affineParentDomain hT q hq)).lt_iff_lt.1 K
  apply Equiv.ext
  intro x
  have H := congrFun h.eq_id (P x)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using H.symm

end JainFirst.NativeInterface.V2.DomainTree

