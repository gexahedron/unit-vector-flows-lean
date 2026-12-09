module

public import JainFirst.ParityBarPaths
public import JainFirst.Unconditional.Marked.Strict.BarCuts
import all JainFirst.ParityBarPaths

/-!
# Labelled families and the bar coalgebra over a finite object type

Fix a finite type `O` of objects. A *labelled family* `LFam ℓ ℓ'` assigns to every path
`X : Fin (n + 1) → O` a multilinear map from the Hom modules of `Q` along `ℓ ∘ X` to the Hom
module of `P` between the end points of `ℓ' ∘ X`. With `ℓ = ℓ' = id` these are the operations of
a category on `O`; with `ℓ = id` they are the components of a functor with object map `ℓ'`.

Because the labels are the objects themselves, every family is one linear map `lTaylor T` out of
one reduced tensor coalgebra, and conversely `extract τ` reads a family off any linear map. On
path words the two constructions are inverse to each other whenever `τ` keeps the end points
(`EndpointLocal`). No naturality in the label set is needed.
-/

public noncomputable section

open scoped TensorProduct BigOperators
open TauCeti ReducedTensorWords
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.BarPaths

namespace JainFirst.Unconditional.Marked.Strict

universe u uq vq up vp w

variable {K : Type w} [CommRing K] {O : Type u} [Fintype O] [DecidableEq O]
  {OQ : Type uq} {Q : ParityLinearQuiver.{uq, vq, w} K OQ} (ℓ : O → OQ)
  {OP : Type up} {P : ParityLinearQuiver.{up, vp, w} K OP} (ℓ' : O → OP)

/-- The reduced bar coalgebra of the labelled Hom modules. -/
abbrev BarWords := ReducedTensorWords K (Edges (Q := Q) ℓ)

/-- A family of multilinear maps on all paths of objects, between labelled Hom modules. -/
abbrev LFam :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O),
    MultilinearMap (RingHom.id K) (fun j : Fin n ↦ Q.hom (ℓ (X j.castSucc)) (ℓ (X j.succ)))
      (P.hom (ℓ' (X 0)) (ℓ' (X (Fin.last n))))

variable {ℓ ℓ'}

/-- The total multilinear map of a family in arity `n`: the sum over all paths. -/
@[expose] def lTotal (T : LFam (Q := Q) (P := P) ℓ ℓ') (n : ℕ) :
    MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ Edges (Q := Q) ℓ) (Edges (Q := P) ℓ') :=
  ∑ p : Fin (n + 1) → O,
    (edgeIn (Q := P) ℓ' (p 0, p (Fin.last n))).compMultilinearMap
      ((T n p).compLinearMap fun j ↦ LinearMap.proj (edge p j))

/-- The labelled Taylor map of a family. -/
@[expose] def lTaylor (T : LFam (Q := Q) (P := P) ℓ ℓ') :
    BarWords (Q := Q) ℓ →ₗ[K] Edges (Q := P) ℓ' :=
  DirectSum.toModule K _ _ fun n ↦ PiTensorProduct.lift (lTotal T n.1)

omit [Fintype O] [DecidableEq O] in
theorem path_eq_of_edges_eq' {n : ℕ} (hn : 0 < n) {p q : Fin (n + 1) → O}
    (h : ∀ j : Fin n, edge p j = edge q j) : p = q := by
  funext j
  refine Fin.cases ?_ (fun k ↦ congrArg Prod.snd (h k)) j
  exact congrArg Prod.fst (h ⟨0, hn⟩)

/-- The labelled Taylor map on a path word is the family on that path. -/
theorem lTaylor_word (T : LFam (Q := Q) (P := P) ℓ ℓ') {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X) :
    lTaylor T (word ℓ hn X x) = edgeIn ℓ' (X 0, X (Fin.last n)) (T n X x) := by
  classical
  rw [word, ReducedTensorWords.of_def, lTaylor, DirectSum.toModule_lof,
    PiTensorProduct.lift.tprod]
  simp only [lTotal, sum_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply]
  rw [Finset.sum_eq_single X]
  · congr 1
    apply MultilinearMap.congr_arg
    funext j
    simp [letters, edgeIn, LinearMap.proj_apply]
  · intro q _ hq
    have h : ∃ j : Fin n, edge q j ≠ edge X j := by
      by_contra! he
      exact hq (path_eq_of_edges_eq' hn he)
    obtain ⟨j, hj⟩ := h
    rw [(T n q).map_coord_zero j, map_zero]
    simp [letters, edgeIn, LinearMap.proj_apply, Pi.single_eq_of_ne hj]
  · simp

/-- Read a family off a linear map: evaluate on the path word and keep the end-point edge. -/
@[expose] def extract (τ : BarWords (Q := Q) ℓ →ₗ[K] Edges (Q := P) ℓ') :
    LFam (Q := Q) (P := P) ℓ ℓ' := fun n X ↦
  if hn : 0 < n then
    (LinearMap.proj (φ := EdgeHom (Q := P) ℓ') (X 0, X (Fin.last n)) ∘ₗ τ ∘ₗ
        ReducedTensorWords.of K _ ⟨n, hn⟩).compMultilinearMap
      ((PiTensorProduct.tprod K).compLinearMap fun j ↦ edgeIn (Q := Q) ℓ (edge X j))
  else 0

omit [Fintype O] in
theorem extract_apply (τ : BarWords (Q := Q) ℓ →ₗ[K] Edges (Q := P) ℓ') {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X) :
    extract τ n X x = τ (word ℓ hn X x) (X 0, X (Fin.last n)) := by
  simp only [extract, dite_eq_left hn, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

/-- `τ` sends a path word into the edge of its end points. -/
@[expose] def EndpointLocal (τ : BarWords (Q := Q) ℓ →ₗ[K] Edges (Q := P) ℓ') : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X),
    τ (word ℓ hn X x) = edgeIn ℓ' (X 0, X (Fin.last n)) (τ (word ℓ hn X x) (X 0, X (Fin.last n)))

theorem lTaylor_endpointLocal (T : LFam (Q := Q) (P := P) ℓ ℓ') : EndpointLocal (lTaylor T) := by
  intro n hn X x
  rw [lTaylor_word]
  simp [edgeIn]

theorem lTaylor_extract_word {τ : BarWords (Q := Q) ℓ →ₗ[K] Edges (Q := P) ℓ'}
    (hτ : EndpointLocal τ) {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q) ℓ X) : lTaylor (extract τ) (word ℓ hn X x) = τ (word ℓ hn X x) := by
  rw [lTaylor_word, extract_apply τ hn, ← hτ]

theorem extract_lTaylor (T : LFam (Q := Q) (P := P) ℓ ℓ') {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → O) : extract (lTaylor T) n X = T n X := by
  ext x
  rw [extract_apply _ hn, lTaylor_word]
  simp [edgeIn]

end JainFirst.Unconditional.Marked.Strict
