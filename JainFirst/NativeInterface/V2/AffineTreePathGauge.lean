module

public import JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
Relative maps of the actual contractions agree with the affine path
coordinates whenever the path is sewn. At a zero edge the first retained
flag along the path determines the exact corner puncture.
-/

open Complex Function Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

/-- A finite coordinate measured in the original tree's root output frame. -/
def absoluteCoordinate (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (x : ℝ) : ℝ :=
  let E := T.affinePathCoefficients hT q v
  E.1 * x + E.2

theorem absoluteCoordinate_child (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (e : Fin T.edges) (x : ℝ) :
    T.absoluteCoordinate hT q e.succ x = T.absoluteCoordinate hT q (T.parent e) (T.edgeCoordinate hT q e x) := by
  unfold absoluteCoordinate
  rw [affinePathCoefficients_succ]
  unfold edgeOffset edgeCoordinate edgeAnchor
  dsimp only
  ring

private theorem realBoundaryPoint_closed (x : ℝ) : realBoundaryPoint x ∈ closedDisc :=
  (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show 0 ≤ (x : ℂ).im by simp)).1

private theorem outputFrame_inv_input (d : Domain n) (i : Fin n) :
    (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d i)) = d.puncture i.succ := by
  rw [← outputFrame_input, (outputFrame d).inverse.1
    (Metric.sphere_subset_closedBall (d.puncture_mem_discBoundary _))]

private theorem affineContract_edgeCoordinate (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (e : Fin T.edges) (he : 0 < p.1 e) (x : ℝ) :
    let G := (T.affineContract hT p hp).gauge
    (G e.succ).toFun ((outputFrame (T.domain e.succ)).invFun (realBoundaryPoint x)) =
      (G (T.parent e)).toFun ((outputFrame (T.domain (T.parent e))).invFun
        (realBoundaryPoint (T.edgeCoordinate hT p.1 e x))) := by
  let G := (T.affineContract hT p hp).gauge
  let L := outputFrame (T.domain e.succ)
  let R := outputFrame (T.domain (T.parent e))
  let s := T.edgeDilation hT p.1 e
  let a := T.firstFiniteCoordinate hT e.succ
  let c := T.edgeAnchor e
  let hs := T.edgeDilation_pos hT p.1 hp e he
  let B := BoundaryAffine.between s a c hs
  have hx := realBoundaryPoint_closed x
  have hz := L.mapsTo_closed_inv hx
  have H := T.affineContract_relative_dilation hT p hp e he hz
  change (G (T.parent e)).invFun ((G e.succ).toFun (L.invFun (realBoundaryPoint x))) =
    R.invFun (B.gauge.toFun (L.toFun (L.invFun (realBoundaryPoint x)))) at H
  rw [L.inverse.2 hx, B.gauge_real, BoundaryAffine.between_apply] at H
  have H' := congrArg (G (T.parent e)).toFun H
  rw [(G (T.parent e)).inverse.2 ((G e.succ).mapsTo_closed hz)] at H'
  exact H'

namespace DownPath

variable {a w : Fin (T.edges + 1)}

theorem absolute_coordinate (P : DownPath T a w) (hT : T.Valid) (q : Fin T.edges → ℝ) (x : ℝ) :
    T.absoluteCoordinate hT q w x = T.absoluteCoordinate hT q a (P.coordinate hT q x) := by
  induction P with
  | nil _ => rfl
  | cons e he P ih =>
    exact ih.trans (he ▸ absoluteCoordinate_child T hT q e (P.coordinate hT q x))

/-- The affine path coordinate is exactly the relative coordinate of the
actual gauges at any parameter that sews the whole path. -/
theorem gauge_coordinate (P : DownPath T a w) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (h : ∀ e ∈ P.edges, 0 < p.1 e) (x : ℝ) :
    let G := (T.affineContract hT p hp).gauge
    (G w).toFun ((outputFrame (T.domain w)).invFun (realBoundaryPoint x)) =
      (G a).toFun ((outputFrame (T.domain a)).invFun (realBoundaryPoint (P.coordinate hT p.1 x))) := by
  induction P with
  | nil _ => rfl
  | cons e he P ih =>
    have he' : 0 < p.1 e := h e (by change e ∈ e :: P.edges; simp)
    have hP : ∀ f ∈ P.edges, 0 < p.1 f := fun f hf ↦ h f (List.mem_cons_of_mem e hf)
    exact (ih hP).trans (he ▸ affineContract_edgeCoordinate T hT p hp e he' (P.coordinate hT p.1 x))

/-- The target flag is the first retained node on a descendant path, or the
original external flag if all its edges are sewn. -/
def limitFlag (P : DownPath T a w) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (j : Fin (T.arity w)) (hj : (⟨w, j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    T.KeptInput {e | q e = 0} := by
  induction P with
  | nil w =>
    exact ⟨⟨w,j⟩, fun e _ he ↦ hj ⟨e,he⟩⟩
  | cons e he _ ih =>
    exact if hz : q e = 0 then keptNodalInput hT ⟨e,hz⟩ else ih j hj

/-- The collapsed flag belongs to the reference fibre. -/
theorem limitFlag_fibre (P : DownPath T a w) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    let A := (T.affineContract hT p hp).contraction
    A.vertex (P.limitFlag hT p.1 j hj).val.1 = A.vertex a := by
  dsimp only
  let A := (T.affineContract hT p hp).contraction
  induction P with
  | nil _ => rfl
  | cons e he P ih =>
    change A.vertex (if hz : p.1 e = 0 then keptNodalInput hT ⟨e,hz⟩
      else P.limitFlag hT p.1 j hj).val.1 = A.vertex _
    split
    · exact congrArg A.vertex he
    · rename_i h
      have hF : A.vertex e.succ = A.vertex (T.parent e) :=
        ((A.fibre _ _).2 (Relation.EqvGen.rel _ _ ⟨e,h,rfl,rfl⟩)).symm
      exact (ih j hj).trans (hF.trans (congrArg A.vertex he))

/-- The finite limit extracted along a descendant path is the actual marked
point of the contracted domain carrying that surviving flag. -/
theorem limitFlag_puncture (P : DownPath T a w) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (j : Fin (T.arity w)) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput) :
    let A := T.affineContract hT p hp
    let x := finiteCoordinate (T.domain w) j
    (A.gauge a).toFun ((outputFrame (T.domain a)).invFun (realBoundaryPoint (P.coordinate hT p.1 x))) =
      A.contraction.tree.inputPoint (A.contraction.inputs (P.limitFlag hT p.1 j hj)) := by
  dsimp only
  let A := T.affineContract hT p hp
  induction P with
  | nil w =>
    change (A.gauge w).toFun ((outputFrame (T.domain w)).invFun
      (realBoundaryPoint (finiteCoordinate (T.domain w) j))) = _
    rw [outputFrame_inv_input]
    exact A.inputPoint_eq ((DownPath.nil w).limitFlag hT p.1 j hj)
  | cons e he P ih =>
    let x := finiteCoordinate (T.domain _) j
    change (A.gauge _).toFun ((outputFrame (T.domain _)).invFun
      (realBoundaryPoint (T.edgeCoordinate hT p.1 e (P.coordinate hT p.1 x)))) =
      A.contraction.tree.inputPoint (A.contraction.inputs (if hz : p.1 e = 0 then keptNodalInput hT ⟨e,hz⟩
        else P.limitFlag hT p.1 j hj))
    split
    · rename_i h
      rw [T.edgeCoordinate_zero hT p.1 e h, ← he]
      change (A.gauge (T.parent e)).toFun ((outputFrame (T.domain (T.parent e))).invFun
        (realBoundaryPoint (finiteCoordinate (T.domain (T.parent e)) (T.slot e)))) = _
      rw [outputFrame_inv_input]
      exact A.inputPoint_eq (keptNodalInput hT ⟨e,h⟩)
    · rename_i h
      rw [← he]
      exact (affineContract_edgeCoordinate T hT p hp e
        (lt_of_le_of_ne (hp e) (fun hz ↦ h hz.symm)) (P.coordinate hT p.1 x)).symm.trans (ih j hj)

end DownPath

end JainFirst.NativeInterface.V2.DomainTree

