module

public import JainFirst.NativeInterface.V2.AffineTreePaths
public import JainFirst.NativeInterface.V2.AffineFibreOriginGauge
public import JainFirst.Floer.AffineNeckFiniteMarks
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineNormalizedNeckFrame
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.Coherence

/-! Relative half-plane coordinates along actual sewn paths in a corner fibre. -/

open Complex Function Metric Relation Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

namespace DownPath

private theorem edges_append {a u v : Fin (T.edges+1)} (P : T.DownPath a u) (Q : T.DownPath u v) :
    (P.append Q).edges = P.edges ++ Q.edges := by
  induction P with
  | nil _ => rfl
  | cons e he P ih =>
    change e :: (P.append Q).edges = e :: (P.edges ++ Q.edges)
    rw [ih]

/-- A path using only sewn edges remains in one actual contraction fibre. -/
theorem sameFibre_of_sewn {keep : Set (Fin T.edges)} (A : EdgeSetContraction T hT keep)
    {a v : Fin (T.edges+1)} (P : T.DownPath a v) (hP : ∀ e ∈ P.edges, e ∉ keep) :
    A.vertex a = A.vertex v := by
  induction P with
  | nil _ => rfl
  | cons e he P ih =>
    have hStep : T.removedJoin keep _ e.succ := ⟨e,hP e List.mem_cons_self,he.symm,rfl⟩
    exact ((A.fibre _ _).2 (EqvGen.rel _ _ hStep)).trans
      (ih fun f hf ↦ hP f (List.mem_cons_of_mem e hf))

end DownPath

namespace EdgeSetContraction

/-- Each original vertex is reached from the origin of its fibre by a directed sewn path. -/
theorem exists_fibreDownPath {keep : Set (Fin T.edges)} (A : EdgeSetContraction T hT keep)
    (v : Fin (T.edges+1)) :
    ∃ P : T.DownPath (A.origin (A.vertex v)) v, ∀ e ∈ P.edges, e ∉ keep := by
  refine (measure (fun a : Fin (T.edges+1) ↦ a.val)).wf.induction
    (C := fun u ↦ ∃ P : T.DownPath (A.origin (A.vertex u)) u, ∀ e ∈ P.edges, e ∉ keep) v ?_
  intro u ih
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨e,rfl⟩
  · rw [A.vertex_zero,A.origin_zero]
    exact ⟨.nil 0,fun _ h ↦ (List.not_mem_nil h).elim⟩
  · by_cases he : e ∈ keep
    · let f := A.retained.symm ⟨e,he⟩
      have hE : (A.retained f).val = e := congrArg Subtype.val (A.retained.apply_symm_apply ⟨e,he⟩)
      have hV : A.vertex e.succ = f.succ := by rw [← hE,A.vertex_child]
      rw [hV,A.origin_succ,hE]
      exact ⟨.nil e.succ,fun _ h ↦ (List.not_mem_nil h).elim⟩
    · have hV : A.vertex (T.parent e) = A.vertex e.succ :=
        (A.fibre _ _).2 (EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)
      rw [← hV]
      obtain ⟨P,hP⟩ := ih (T.parent e) (hT.2.1 e)
      refine ⟨P.append (.cons e rfl (.nil e.succ)),?_⟩
      intro f hf
      rw [DownPath.edges_append] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hP f hf
      · change f ∈ [e] at hf
        exact (List.mem_singleton.mp hf) ▸ he

end EdgeSetContraction

variable (T : DomainTree O) (hT : T.Valid) {b : ℕ}
  (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)

local notation "A" => T.affineContract hT p hp
local notation "g" => AffineContraction.gauge A

private theorem relative_preserves_output {a v : Fin (T.edges+1)}
    (hv : (A).contraction.vertex a = (A).contraction.vertex v) :
    (g v).toFun ((T.domain v).puncture 0) = (g a).toFun ((T.domain a).puncture 0) := by
  rw [(A).outputPoint_eq v,(A).outputPoint_eq a,hv]

private theorem relative_edge_outputCoordinate (e : Fin T.edges) (he : 0 < p.1 e)
    {z : ℂ} (hz : z ∈ closedDisc) (hz₀ : z ≠ (T.domain e.succ).puncture 0) :
    outputHalfPlaneCoordinate (T.domain (T.parent e))
      ((g (T.parent e)).invFun ((g e.succ).toFun z)) =
      (T.edgeDilation hT p.1 e : ℂ) * outputHalfPlaneCoordinate (T.domain e.succ) z +
        (T.edgeCoordinate hT p.1 e 0 : ℂ) := by
  have h := T.affineContract_neckCoordinate_closed hT p hp e he hz hz₀
  dsimp only at h
  change _ - (finiteCoordinate (T.domain (T.parent e)) (T.slot e) : ℂ) = _ at h
  have hFirst : finiteCoordinate (T.domain e.succ) (T.affineFirstInput hT e.succ) =
      T.firstFiniteCoordinate hT e.succ := by
    unfold affineFirstInput firstFiniteCoordinate
    rfl
  rw [hFirst] at h
  rw [edgeCoordinate,edgeAnchor]
  push_cast
  linear_combination h

set_option maxHeartbeats 2300000 in
/-- The exact relative coordinate is the affine map of the directed path,
including at mixed corners where other nodes are retained. -/
theorem DownPath.affineRelative_outputCoordinate {a v : Fin (T.edges+1)} (P : T.DownPath a v)
    (hP : ∀ e ∈ P.edges, 0 < p.1 e) {z : ℂ} (hz : z ∈ closedDisc)
    (hz₀ : z ≠ (T.domain v).puncture 0) :
    outputHalfPlaneCoordinate (T.domain a) ((g a).invFun ((g v).toFun z)) =
      (P.dilation hT p.1 : ℂ) * outputHalfPlaneCoordinate (T.domain v) z +
        (P.coordinate hT p.1 0 : ℂ) := by
  induction P with
  | nil v =>
    rw [(g v).inverse.1 hz]
    simp [DownPath.dilation,DownPath.coordinate]
  | @cons a' v' e he P ih =>
    subst a'
    let y := (g e.succ).invFun ((g v').toFun z)
    have hy : y ∈ closedDisc := (g e.succ).mapsTo_closed_inv ((g v').mapsTo_closed hz)
    have hF : (A).contraction.vertex e.succ = (A).contraction.vertex v' :=
      DownPath.sameFibre_of_sewn (A).contraction P (fun f hf ↦ (hP f (List.mem_cons_of_mem e hf)).ne')
    have hY := (g e.succ).inverse.2 ((g v').mapsTo_closed hz)
    change (g e.succ).toFun y = (g v').toFun z at hY
    have hy₀ : y ≠ (T.domain e.succ).puncture 0 := by
      intro hy'
      have H := hY
      rw [hy',← relative_preserves_output T hT p hp hF] at H
      exact hz₀ ((g v').inverse.1.injOn hz
        (sphere_subset_closedBall ((T.domain v').puncture_mem_discBoundary 0)) H.symm)
    rw [← hY,relative_edge_outputCoordinate T hT p hp e (hP e List.mem_cons_self) hy hy₀]
    have hP' : ∀ f ∈ P.edges, 0 < p.1 f := fun f hf ↦ hP f (List.mem_cons_of_mem e hf)
    change _ * outputHalfPlaneCoordinate (T.domain e.succ) y + _ = _
    rw [ih hP' hz₀]
    change _ = ((T.edgeDilation hT p.1 e * P.dilation hT p.1 : ℝ) : ℂ) *
      outputHalfPlaneCoordinate (T.domain v') z + (T.edgeCoordinate hT p.1 e (P.coordinate hT p.1 0) : ℂ)
    unfold edgeCoordinate edgeAnchor
    push_cast
    ring

end JainFirst.NativeInterface.V2.DomainTree
