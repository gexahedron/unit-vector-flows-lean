module

public import JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Data.List.Basic

/-!
Rooted paths isolate the one common ancestor and then the distinct outgoing
flags of any two components. Their affine actions extend to zero edge scales.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

variable {O : Type} {T : DomainTree O}

/-- A downward flag path keeps the actual edges and both endpoint vertices. -/
inductive DownPath (T : DomainTree O) : Fin (T.edges + 1) → Fin (T.edges + 1) → Type
  | nil (v : Fin (T.edges + 1)) : DownPath T v v
  | cons {v w : Fin (T.edges + 1)} (e : Fin T.edges) (he : T.parent e = v)
      (tail : DownPath T e.succ w) : DownPath T v w

namespace DownPath

variable {a v w : Fin (T.edges + 1)}

def append (p : DownPath T a v) (q : DownPath T v w) : DownPath T a w := by
  induction p with
  | nil _ => exact q
  | cons e he p ih => exact .cons e he (ih q)

def edges (p : DownPath T a w) : List (Fin T.edges) := by
  induction p with
  | nil _ => exact []
  | cons e _ _ tail => exact e :: tail

theorem start_le_end (p : DownPath T a w) (hT : T.Valid) : a ≤ w := by
  induction p with
  | nil _ => exact le_rfl
  | cons e he _ ih => exact (he ▸ (hT.2.1 e).le).trans ih

theorem incoming_mem (p : DownPath T a w) (e : Fin T.edges) (h : e.succ = w)
    (ha : a ≠ w) : e ∈ p.edges := by
  induction p with
  | nil v => exact (ha rfl).elim
  | cons f hf tail ih =>
    change e ∈ f :: tail.edges
    by_cases he : e = f
    · exact List.mem_cons.2 (Or.inl he)
    · exact List.mem_cons_of_mem f (ih h fun hEq ↦ he (Fin.succ_injective _ (h.trans hEq.symm)))

/-- The unique parent of each non-root vertex gives a path from the root. -/
def fromRoot (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) : DownPath T 0 v := by
  match v with
  | ⟨0, _⟩ => exact .nil 0
  | ⟨n + 1, hn⟩ =>
    let e : Fin T.edges := ⟨n, by omega⟩
    exact (fromRoot T hT (T.parent e)).append (.cons e rfl (.nil e.succ))
termination_by v.val
decreasing_by
  exact hT.2.1 e

/-- One path can start at the common vertex, or both paths leave it at
distinct flags. -/
inductive Fork (T : DomainTree O) :
    Fin (T.edges + 1) → Fin (T.edges + 1) → Fin (T.edges + 1) → Type
  | left {a w : Fin (T.edges + 1)} (p : DownPath T a w) : Fork T a a w
  | right {a v : Fin (T.edges + 1)} (e : Fin T.edges) (he : T.parent e = a)
      (p : DownPath T e.succ v) : Fork T a v a
  | split {a v w : Fin (T.edges + 1)} (e f : Fin T.edges) (he : T.parent e = a) (hf : T.parent f = a)
      (hne : e ≠ f) (p : DownPath T e.succ v) (q : DownPath T f.succ w) : Fork T a v w

def fork (p : DownPath T a v) (q : DownPath T a w) :
    Σ l, Fork T l v w := by
  induction p generalizing w with
  | nil a => exact ⟨a, .left q⟩
  | cons e he p ih =>
    cases q with
    | nil => exact ⟨_, .right e he p⟩
    | cons f hf q =>
      by_cases h : e = f
      · subst f
        exact ih q
      · exact ⟨_, .split e f he hf h p q⟩

end DownPath

/-- The original parent coordinate of the selected input flag. -/
def edgeAnchor (T : DomainTree O) (e : Fin T.edges) : ℝ :=
  finiteCoordinate (T.domain (T.parent e)) (T.slot e)

/-- Extension of the actual relative edge map to a zero dilation. -/
def edgeCoordinate (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (e : Fin T.edges) (x : ℝ) : ℝ :=
  T.edgeAnchor e + T.edgeDilation hT q e * (x - T.firstFiniteCoordinate hT e.succ)

theorem edgeCoordinate_zero (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (e : Fin T.edges) (h : q e = 0) (x : ℝ) :
    T.edgeCoordinate hT q e x = T.edgeAnchor e := by
  simp [edgeCoordinate, edgeDilation_zero T hT q e h]

namespace DownPath

variable {a w : Fin (T.edges + 1)}

/-- The actual composition towards an ancestor at a finite real point. -/
def coordinate (p : DownPath T a w) (hT : T.Valid) (q : Fin T.edges → ℝ) (x : ℝ) : ℝ := by
  induction p with
  | nil _ => exact x
  | cons e _ _ tail => exact T.edgeCoordinate hT q e tail

def dilation (p : DownPath T a w) (hT : T.Valid) (q : Fin T.edges → ℝ) : ℝ := by
  induction p with
  | nil _ => exact 1
  | cons e _ _ tail => exact T.edgeDilation hT q e * tail

theorem coordinate_sub (p : DownPath T a w) (hT : T.Valid)
    (q : Fin T.edges → ℝ) (x y : ℝ) :
    p.coordinate hT q x - p.coordinate hT q y = p.dilation hT q * (x - y) := by
  induction p with
  | nil _ => simp [coordinate, dilation]
  | cons e he p ih =>
    change T.edgeCoordinate hT q e (p.coordinate hT q x) -
      T.edgeCoordinate hT q e (p.coordinate hT q y) =
        T.edgeDilation hT q e * p.dilation hT q * (x - y)
    unfold edgeCoordinate
    linear_combination T.edgeDilation hT q e * ih

theorem coordinate_tendsto (p : DownPath T a w) (hT : T.Valid)
    (qs : ℕ → Fin T.edges → ℝ) (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hl : ∀ e, Tendsto (fun k ↦ qs k e) atTop (𝓝 (q e)))
    (xs : ℕ → ℝ) (x : ℝ) (hx : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun k ↦ p.coordinate hT (qs k) (xs k)) atTop (𝓝 (p.coordinate hT q x)) := by
  induction p with
  | nil _ => exact hx
  | cons e he p ih =>
    exact tendsto_const_nhds.add
      ((edgeDilation_tendsto T hT qs q hq hl e).mul (ih.sub tendsto_const_nhds))

theorem dilation_tendsto (p : DownPath T a w) (hT : T.Valid)
    (qs : ℕ → Fin T.edges → ℝ) (q : Fin T.edges → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hl : ∀ e, Tendsto (fun k ↦ qs k e) atTop (𝓝 (q e))) :
    Tendsto (fun k ↦ p.dilation hT (qs k)) atTop (𝓝 (p.dilation hT q)) := by
  induction p with
  | nil _ => exact tendsto_const_nhds
  | cons e he p ih => exact (edgeDilation_tendsto T hT qs q hq hl e).mul ih

theorem dilation_pos (p : DownPath T a w) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 ≤ q e) (h : ∀ e ∈ p.edges, 0 < q e) : 0 < p.dilation hT q := by
  induction p with
  | nil _ => exact one_pos
  | cons e he p ih =>
    exact mul_pos (edgeDilation_pos T hT q hq e (h e (List.mem_cons.2 (Or.inl rfl)))) (ih fun f hf ↦
      h f (List.mem_cons_of_mem e hf))

theorem dilation_zero (p : DownPath T a w) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (e : Fin T.edges) (he : e ∈ p.edges) (h : q e = 0) : p.dilation hT q = 0 := by
  induction p with
  | nil _ => exact (List.not_mem_nil he).elim
  | cons f hf p ih =>
    change e ∈ f :: p.edges at he
    change T.edgeDilation hT q f * p.dilation hT q = 0
    rcases List.mem_cons.1 he with rfl | he
    · rw [T.edgeDilation_zero hT q e h, zero_mul]
    · rw [ih he, mul_zero]

end DownPath

end JainFirst.NativeInterface.V2.DomainTree

