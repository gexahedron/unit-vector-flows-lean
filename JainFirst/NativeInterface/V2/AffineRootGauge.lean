module

public import JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
public import JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
The affine contractions preserve the original root output frame. A positive
sewing with at least one edge has root output at the Cayley point `1`.
-/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineBounded_root_frame (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) (z : ℂ) :
    let A := affineBounded fuel T hT p hp hF
    (outputFrame (A.contraction.tree.domain 0)).toFun ((A.gauge 0).toFun z) =
      (outputFrame (T.domain 0)).toFun z := by
  dsimp only
  induction fuel generalizing T z with
  | zero =>
    rw [affineBounded]
    rfl
  | succ fuel ih =>
    classical
    by_cases hall : ∀ e, p e = 0
    · rw [affineBounded, dite_eq_left hall]
      rfl
    · rw [affineBounded, dite_eq_right hall]
      let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have ha : p a ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem sewn hn)).2
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (lt_of_le_of_ne (hp a) ha.symm)
      have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
      let A := singleAffineContraction T hT a r hr hr'
      let U := A.contraction.tree
      let q (e : Fin U.edges) := p (A.contraction.retained e).val
      have hq (e : Fin U.edges) : 0 ≤ q e := hp _
      have hFuel : U.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := affineBounded fuel U A.contraction.valid q hq hFuel
      change (outputFrame (B.contraction.tree.domain 0)).toFun
        ((B.gauge (A.contraction.vertex 0)).toFun ((A.gauge 0).toFun z)) = _
      rw [A.contraction.vertex_zero, ih U A.contraction.valid q hq hFuel ((A.gauge 0).toFun z)]
      have hRoot : (0 : Fin (T.edges + 1)) ≠ a.succ := a.succ_ne_zero.symm
      have hFrame := single_frame hT a r hr hr' 0 hRoot z
      change (outputFrame (U.domain (A.contraction.vertex 0))).toFun ((A.gauge 0).toFun z) = _ at hFrame
      rw [A.contraction.vertex_zero] at hFrame
      exact hFrame

/-- The original root and the tracked root fibre have identical Cayley
coordinates under the actual contraction gauge. -/
theorem affineContract_root_frame (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (z : ℂ) :
    let A := T.affineContract hT p hp
    (outputFrame (A.contraction.tree.domain 0)).toFun ((A.gauge 0).toFun z) =
      (outputFrame (T.domain 0)).toFun z :=
  affineBounded_root_frame T.edges T hT p.1 hp le_rfl z

private theorem affineBounded_positive_output (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel) (hn : 0 < T.edges) :
    ((affineBounded fuel T hT p (fun e ↦ (hp e).le) hF).contraction.tree.domain 0).puncture 0 = 1 := by
  induction fuel generalizing T with
  | zero => omega
  | succ fuel ih =>
    let a := lastEdge T hn
    let r := oneNodeScale (p a)
    have hr : 0 < r := oneNodeScale_pos (hp a)
    have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    let q (e : Fin U.edges) := p (A.contraction.retained e).val
    have hq (e : Fin U.edges) : 0 < q e := hp _
    have hFuel : U.edges ≤ fuel := by
      change T.edges - 1 ≤ fuel
      omega
    have hStep := affineBounded_pos_step fuel T hT p hp hF hn
    change (affineBounded (fuel + 1) T hT p (fun e ↦ (hp e).le) hF).contraction.tree =
      (affineBounded fuel U A.contraction.valid q (fun e ↦ (hq e).le) hFuel).contraction.tree at hStep
    rw [hStep]
    rcases Nat.eq_zero_or_pos U.edges with hzero | hpos
    · rw [affineBounded_zeroEdges fuel U A.contraction.valid q (fun e ↦ (hq e).le) hFuel hzero]
      have he : T.edges = 1 := by
        change T.edges - 1 = 0 at hzero
        omega
      have hPar : T.parent a = 0 := by
        apply Fin.ext
        have h := hT.2.1 a
        have ha := a.isLt
        change (T.parent a).val < a.val + 1 at h
        change (T.parent a).val = 0
        omega
      let D := sewnDomain hT a r hr hr'
      have hMerge : (retainedVertices a 0).val = T.parent a :=
        (retainedVertices_zero a).trans hPar.symm
      have hAr : U.arity 0 = mergedArity a := ite_eq_left hMerge
      have hDom : HEq (U.domain 0) D := contractEdge_domain_at_merge hT a D 0 hMerge
      exact (TwoEdgeCorner.puncture_eq_of_heq_domains hAr hDom (i := 0) (j := 0) rfl).trans
        (mergedDomain_output _ _ _ _ _ _ _)
    · exact ih U A.contraction.valid q hq hFuel hpos

/-- With a positive number of sewn edges, the final root output is `1`. -/
theorem affineContract_positive_output (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (hn : 0 < T.edges) :
    ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.domain 0).puncture 0 = 1 :=
  affineBounded_positive_output T.edges T hT p.1 hp le_rfl hn

end JainFirst.NativeInterface.V2.DomainTree
