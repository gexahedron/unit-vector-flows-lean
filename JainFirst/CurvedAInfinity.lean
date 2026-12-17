module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.Graded.Insertion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Curved parity-graded A∞ categories

Inputs follow the path from its source to its target. Thus the input tuple for the composite of
`f : X ⟶ Y` followed by `g : Y ⟶ Z` is `(f, g)`. The operation of arity `k` has parity
`2 - k`. In characteristic two all signs in the Stasheff identities are `+1`, including
the signs of nullary insertions.

Split inclusions into a common module let us use the same ambient type in every slot.
Any family of graded Hom
modules has such a realization by `ParityLinearQuiver.ofHom`. Paths, including the empty path
at each object, have their own operations. Curvature therefore makes sense with any object set.

The defining laws allow nonunital A∞ categories. The hypotheses for passing from Floer counts
to these laws, and for obtaining units on cohomology, are given in the respective modules.
-/

public noncomputable section

open scoped BigOperators DirectSum
open TauCeti

namespace JainFirst

universe u v w

/-- A family of parity-graded Hom modules with split inclusions into a common module. -/
structure ParityLinearQuiver (R : Type w) [CommRing R] (O : Type u) where
  /-- The Hom module for each ordered pair. -/
  hom : O → O → ModuleCat.{v} R
  /-- The parity grading of the Hom module. -/
  grading (X Y : O) : InternalGrading R (hom X Y) (ZMod 2)
  /-- An ambient module used to assemble insertions on composable paths. -/
  ambient : ModuleCat.{max u v} R
  /-- Include a Hom module into the ambient module. -/
  ι (X Y : O) : hom X Y →ₗ[R] ambient
  /-- Read a component of the ambient module. -/
  π (X Y : O) : ambient →ₗ[R] hom X Y
  /-- Projection onto a component inverts its inclusion. -/
  π_ι (X Y : O) (x : hom X Y) : π X Y (ι X Y x) = x

attribute [simp] ParityLinearQuiver.π_ι

namespace ParityLinearQuiver

variable {R : Type w} [CommRing R] {O : Type u}

/-- Realize an arbitrary family of graded Hom modules using its external direct sum. -/
@[expose]
def ofHom (H : O → O → ModuleCat.{v} R)
    (G : ∀ X Y, InternalGrading R (H X Y) (ZMod 2)) : ParityLinearQuiver R O where
  hom := H
  grading := G
  ambient := ModuleCat.of R (⨁ p : O × O, H p.1 p.2)
  ι X Y := by
    classical
    exact DirectSum.lof R _ (fun p : O × O ↦ H p.1 p.2) (X, Y)
  π X Y := by
    classical
    exact DirectSum.component R _ (fun p : O × O ↦ H p.1 p.2) (X, Y)
  π_ι X Y x := by
    classical
    exact DirectSum.component.lof_self (M := fun p : O × O ↦ H p.1 p.2) R (X, Y) x

/-- Pull back the Hom modules and operation domains along a map of object labels. -/
@[expose]
def pullback (Q : ParityLinearQuiver.{u, v, w} R O) {O' : Type u} (f : O' → O) :
    ParityLinearQuiver.{u, v, w} R O' where
  hom X Y := Q.hom (f X) (f Y)
  grading X Y := Q.grading (f X) (f Y)
  ambient := Q.ambient
  ι X Y := Q.ι (f X) (f Y)
  π X Y := Q.π (f X) (f Y)
  π_ι X Y := Q.π_ι (f X) (f Y)

/-- A multilinear operation on the indicated composable path. -/
abbrev PathOperation (Q : ParityLinearQuiver R O) {n : ℕ} (X : Fin (n + 1) → O) :=
  MultilinearMap (RingHom.id R) (fun i : Fin n ↦ Q.hom (X i.castSucc) (X i.succ))
    (Q.hom (X 0) (X (Fin.last n)))

/-- A family of operations on all composable paths in a quiver. -/
abbrev Operations (Q : ParityLinearQuiver R O) :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O), Q.PathOperation X

namespace Operations

variable {Q : ParityLinearQuiver R O} (m : Q.Operations)

/-- Pull back each path operation along the object map, keeping the Hom modules. -/
@[expose]
def pullback {O' : Type u} (f : O' → O) : (Q.pullback f).Operations :=
  fun n X ↦ m n (f ∘ X)

/-- Evaluate a path operation by projecting its inputs and including its output. -/
@[expose]
def extend {n : ℕ} (X : Fin (n + 1) → O) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ Q.ambient) Q.ambient :=
  (Q.ι (X 0) (X (Fin.last n))).compMultilinearMap
    ((m n X).compLinearMap fun i ↦ Q.π (X i.castSucc) (X i.succ))

/-- The value of the ambient extension in terms of the component projections. -/
theorem extend_apply {n : ℕ} (X : Fin (n + 1) → O) (x : Fin n → Q.ambient) :
    m.extend X x =
      Q.ι (X 0) (X (Fin.last n)) (m n X fun i ↦ Q.π (X i.castSucc) (X i.succ) (x i)) := by
  simp only [extend, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]

/-- On included inputs, the extended operation is the included value of the path operation. -/
@[simp]
theorem extend_included {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    m.extend X (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)) =
      Q.ι (X 0) (X (Fin.last n)) (m n X x) := by
  simp [extend_apply]

end Operations
end ParityLinearQuiver

/-- A block in a path of arity `n`, indexed by its length, then by its starting position.
Length zero is allowed, at any of the `n + 1` vertices. -/
abbrev AInfinityBlock (n : ℕ) := Σ s : Fin (n + 1), Fin (n - (s : ℕ) + 1)

namespace AInfinityBlock

variable {n : ℕ}

/-- The length of the block. -/
abbrev length (b : AInfinityBlock n) : ℕ := b.1

/-- The number of inputs before the block. -/
abbrev start (b : AInfinityBlock n) : ℕ := b.2

/-- The number of inputs after the block. -/
abbrev tail (b : AInfinityBlock n) : ℕ := n - b.length - b.start

/-- The arity after replacing the block by a single input. -/
abbrev outerArity (b : AInfinityBlock n) : ℕ := b.start + 1 + b.tail

/-- The prefix, block, and suffix exhaust the original arity. -/
theorem arity (b : AInfinityBlock n) : b.start + b.length + b.tail = n := by
  have h := b.1.isLt
  have h' := b.2.isLt
  dsimp [start, length, tail] at *
  omega

/-- The consecutive subpath consumed by the inner operation. -/
@[expose]
def innerPath (b : AInfinityBlock n) {O : Type u} (X : Fin (n + 1) → O) :
    Fin (b.length + 1) → O :=
  fun i ↦ X ⟨b.start + i, by have := b.arity; omega⟩

/-- The outer path, with the block replaced by an edge joining its endpoints. -/
@[expose]
def outerPath (b : AInfinityBlock n) {O : Type u} (X : Fin (n + 1) → O) :
    Fin (b.outerArity + 1) → O :=
  fun i ↦ X ⟨if i ≤ b.start then i else i + b.length - 1, by
    have := b.arity
    have := i.isLt
    dsimp [outerArity] at *
    split <;> omega⟩

/-- The index of an input of the original path from its position in one of the three blocks. -/
def inputIndex (b : AInfinityBlock n) :
    Fin b.start ⊕ (Fin b.length ⊕ Fin b.tail) ≃ Fin n :=
  (Fin.blockEquiv b.start b.length b.tail).trans (finCongr b.arity)

/-- The inputs of the inner operation, in order. -/
def innerInputs (b : AInfinityBlock n) {M : Type*} (x : Fin n → M) : Fin b.length → M :=
  fun i ↦ x ⟨b.start + i, by have := b.arity; have := i.isLt; omega⟩

private theorem innerInputs_eq (b : AInfinityBlock n) {M : Type*} (x : Fin n → M)
    (i : Fin b.length) :
    b.innerInputs x i = x (b.inputIndex (.inr (.inl i))) := by
  unfold innerInputs
  apply congrArg x
  apply Fin.ext
  simp [inputIndex]

/-- Replace a block of inputs by one element, keeping the prefix and suffix in order. -/
def replaceInputs (b : AInfinityBlock n) {M : Type*} (x : Fin n → M) (z : M) :
    Fin b.outerArity → M :=
  fun i ↦ if h : (i : ℕ) < b.start then
    x ⟨i, by have := b.arity; omega⟩
  else if h' : (i : ℕ) = b.start then z
  else x ⟨(i : ℕ) + b.length - 1, by
    have := b.arity
    have := i.isLt
    dsimp only [outerArity] at *
    omega⟩

private theorem replaceInputs_eq (b : AInfinityBlock n) {M : Type*} (x : Fin n → M)
    (z : M) (i : Fin b.outerArity) :
    b.replaceInputs x z i = Sum.elim (fun j ↦ x (b.inputIndex (.inl j)))
      (Sum.elim (fun _ ↦ z) (fun j ↦ x (b.inputIndex (.inr (.inr j)))))
      ((Fin.oneSlotEquiv b.start b.tail).symm i) := by
  let e := Fin.oneSlotEquiv b.start b.tail
  obtain ⟨j, rfl⟩ := e.surjective i
  change b.replaceInputs x z (e j) = Sum.elim _ (Sum.elim _ _) (e.symm (e j))
  rw [e.symm_apply_apply]
  rcases j with j | (j | j)
  · have hj := j.isLt
    unfold replaceInputs
    simp only [e, Fin.oneSlotEquiv_inl_val, dite_eq_left hj, Sum.elim_inl]
    congr 1
    apply Fin.ext
    simp [inputIndex]
  · cases j
    unfold replaceInputs
    simp [e]
  · unfold replaceInputs
    simp only [e, Fin.oneSlotEquiv_suffix_val,
      dite_eq_right (by omega : ¬ b.start + 1 + ↑j < b.start),
      dite_eq_right (by omega : b.start + 1 + ↑j ≠ b.start), Sum.elim_inr]
    congr 1
    apply Fin.ext
    simp [inputIndex]
    omega

private def edge {O : Type u} {k : ℕ} (X : Fin (k + 1) → O) (i : Fin k) : O × O :=
  (X i.castSucc, X i.succ)

private abbrev OuterSlot (b : AInfinityBlock n) := Fin b.start ⊕ (Unit ⊕ Fin b.tail)

private def outerIndex (b : AInfinityBlock n) : b.OuterSlot ≃ Fin b.outerArity :=
  Fin.oneSlotEquiv b.start b.tail

private def slotEndpoints (b : AInfinityBlock n) {O : Type u} (X : Fin (n + 1) → O) :
    b.OuterSlot → O × O
  | .inl j => edge X (b.inputIndex (.inl j))
  | .inr (.inl _) => (b.innerPath X 0, b.innerPath X (Fin.last b.length))
  | .inr (.inr j) => edge X (b.inputIndex (.inr (.inr j)))

private theorem inner_edge (b : AInfinityBlock n) {O : Type u} (X : Fin (n + 1) → O)
    (i : Fin b.length) : edge (b.innerPath X) i = edge X (b.inputIndex (.inr (.inl i))) := by
  apply Prod.ext <;> apply congrArg X <;> apply Fin.ext
  · simp [inputIndex]
  · simp [inputIndex, Nat.add_assoc]

private theorem outer_edge (b : AInfinityBlock n) {O : Type u} (X : Fin (n + 1) → O)
    (i : b.OuterSlot) : edge (b.outerPath X) (b.outerIndex i) = b.slotEndpoints X i := by
  rcases i with j | (j | j)
  · have hj := j.isLt
    apply Prod.ext <;> apply congrArg X <;> apply Fin.ext
    all_goals
      dsimp only [edge, outerPath, slotEndpoints, Fin.val_mk, Fin.val_castSucc, Fin.val_succ]
      simp only [outerIndex, inputIndex, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        Fin.oneSlotEquiv_inl_val, Fin.blockEquiv_inl_val]
      split <;> omega
  · cases j
    apply Prod.ext <;> apply congrArg X <;> apply Fin.ext
    all_goals
      dsimp only [edge, outerPath, slotEndpoints, innerPath, Fin.val_mk, Fin.val_castSucc,
        Fin.val_succ]
      simp only [outerIndex, Fin.oneSlotEquiv_middle_val, Fin.val_last, Fin.val_zero]
      split <;> omega
  · apply Prod.ext <;> apply congrArg X <;> apply Fin.ext
    all_goals
      dsimp only [edge, outerPath, slotEndpoints, Fin.val_mk, Fin.val_castSucc, Fin.val_succ]
      simp only [outerIndex, inputIndex, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        Fin.oneSlotEquiv_suffix_val, Fin.blockEquiv_suffix_val]
      split <;> omega

/-- Collapsing a block preserves the overall endpoints, also for an empty block. -/
theorem outer_endpoints (b : AInfinityBlock n) {O : Type u} (X : Fin (n + 1) → O) :
    (b.outerPath X 0, b.outerPath X (Fin.last b.outerArity)) = (X 0, X (Fin.last n)) := by
  apply Prod.ext <;> apply congrArg X <;> apply Fin.ext
  · simp
  · have h := b.arity
    dsimp only [outerPath, Fin.val_mk, Fin.val_last, outerArity]
    split <;> omega

variable {O : Type u} {H : O → O → Type v}

private theorem map_transport {M : Type*} (f : ∀ X Y, H X Y → M)
    {p q : O × O} (h : p = q) (a : H p.1 p.2) :
    f q.1 q.2 (cast (congrArg (fun p : O × O ↦ H p.1 p.2) h) a) = f p.1 p.2 a := by
  subst q
  rfl

/-- Restrict a typed tuple of inputs to the inner path. -/
def innerTuple (b : AInfinityBlock n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, H (X i.castSucc) (X i.succ)) :
    ∀ i : Fin b.length, H (b.innerPath X i.castSucc) (b.innerPath X i.succ) :=
  fun i ↦ cast (congrArg (fun p : O × O ↦ H p.1 p.2) (b.inner_edge X i).symm)
    (x (b.inputIndex (.inr (.inl i))))

private def slotValue (b : AInfinityBlock n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, H (X i.castSucc) (X i.succ))
    (y : H (b.innerPath X 0) (b.innerPath X (Fin.last b.length))) :
    (i : b.OuterSlot) → H (b.slotEndpoints X i).1 (b.slotEndpoints X i).2
  | .inl j => x (b.inputIndex (.inl j))
  | .inr (.inl _) => y
  | .inr (.inr j) => x (b.inputIndex (.inr (.inr j)))

/-- Collapse a typed tuple on the indicated block and insert the proposed intermediate output. -/
def replaceTuple (b : AInfinityBlock n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, H (X i.castSucc) (X i.succ))
    (y : H (b.innerPath X 0) (b.innerPath X (Fin.last b.length))) :
    ∀ i : Fin b.outerArity, H (b.outerPath X i.castSucc) (b.outerPath X i.succ) :=
  fun i ↦
    let j := b.outerIndex.symm i
    let h := (congrArg (edge (b.outerPath X)) (b.outerIndex.apply_symm_apply i)).symm.trans
      (b.outer_edge X j)
    cast (congrArg (fun p : O × O ↦ H p.1 p.2) h.symm) (b.slotValue X x y j)

/-- View an output generator of the original path as an output of the shortened path. -/
@[expose]
def outerOutput (b : AInfinityBlock n) (X : Fin (n + 1) → O)
    (z : H (X 0) (X (Fin.last n))) :
    H (b.outerPath X 0) (b.outerPath X (Fin.last b.outerArity)) :=
  cast (congrArg (fun p : O × O ↦ H p.1 p.2) (b.outer_endpoints X).symm) z

/-- Mapping typed inputs to a common carrier commutes with taking the inner tuple. -/
theorem map_innerTuple (b : AInfinityBlock n) (X : Fin (n + 1) → O) {M : Type*}
    (f : ∀ X Y, H X Y → M) (x : ∀ i : Fin n, H (X i.castSucc) (X i.succ)) :
    (fun i ↦ f (b.innerPath X i.castSucc) (b.innerPath X i.succ) (b.innerTuple X x i)) =
      b.innerInputs (fun i ↦ f (X i.castSucc) (X i.succ) (x i)) := by
  funext i
  rw [innerInputs_eq, innerTuple]
  exact map_transport f (b.inner_edge X i).symm _

/-- Mapping typed inputs to a common carrier commutes with replacement of a block. -/
theorem map_replaceTuple (b : AInfinityBlock n) (X : Fin (n + 1) → O) {M : Type*}
    (f : ∀ X Y, H X Y → M) (x : ∀ i : Fin n, H (X i.castSucc) (X i.succ))
    (y : H (b.innerPath X 0) (b.innerPath X (Fin.last b.length))) :
    (fun i ↦ f (b.outerPath X i.castSucc) (b.outerPath X i.succ) (b.replaceTuple X x y i)) =
      b.replaceInputs (fun i ↦ f (X i.castSucc) (X i.succ) (x i))
        (f (b.innerPath X 0) (b.innerPath X (Fin.last b.length)) y) := by
  funext i
  rw [replaceTuple, replaceInputs_eq]
  refine (map_transport f
    ((congrArg (edge (b.outerPath X)) (b.outerIndex.apply_symm_apply i)).symm.trans
      (b.outer_edge X (b.outerIndex.symm i))).symm _).trans ?_
  change f _ _ (b.slotValue X x y (b.outerIndex.symm i)) =
    Sum.elim _ (Sum.elim _ _) (b.outerIndex.symm i)
  rcases b.outerIndex.symm i with j | (j | j) <;> rfl

/-- Viewing an output in the shortened path does not change its image in a common carrier. -/
theorem map_outerOutput (b : AInfinityBlock n) (X : Fin (n + 1) → O) {M : Type*}
    (f : ∀ X Y, H X Y → M) (z : H (X 0) (X (Fin.last n))) :
    f (b.outerPath X 0) (b.outerPath X (Fin.last b.outerArity)) (b.outerOutput X z) =
      f (X 0) (X (Fin.last n)) z :=
  map_transport f (b.outer_endpoints X).symm _

end AInfinityBlock

namespace ParityLinearQuiver.Operations

variable {R : Type w} [CommRing R] {O : Type u} {Q : ParityLinearQuiver R O}
  (m : Q.Operations)

/-- The term of the Stasheff identity obtained by inserting the inner operation on the block. -/
@[expose]
def insertion {n : ℕ} (X : Fin (n + 1) → O) (b : AInfinityBlock n) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ Q.ambient) Q.ambient :=
  (MultilinearMap.oneSlot
    ((m.extend (b.outerPath X)).domDomCongr (Fin.oneSlotEquiv b.start b.tail).symm)
    (m.extend (b.innerPath X))).domDomCongr b.inputIndex

/-- The insertion term evaluated on inputs. -/
theorem insertion_apply {n : ℕ} (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : Fin n → Q.ambient) :
    m.insertion X b x =
      m.extend (b.outerPath X)
        (b.replaceInputs x (m.extend (b.innerPath X) (b.innerInputs x))) := by
  simp only [insertion, MultilinearMap.domDomCongr_apply, MultilinearMap.oneSlot_apply]
  apply congrArg (m.extend (b.outerPath X))
  funext i
  rw [AInfinityBlock.replaceInputs_eq]
  have h : b.innerInputs x = fun j ↦ x (b.inputIndex (.inr (.inl j))) :=
    funext (AInfinityBlock.innerInputs_eq b x)
  rw [h]

/-- For fixed exterior inputs, the outer operation is linear in the inserted value. -/
def outerLinear {n : ℕ} (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : Fin n → Q.ambient) : Q.ambient →ₗ[R] Q.ambient :=
  let e := Fin.oneSlotEquiv b.start b.tail
  ((m.extend (b.outerPath X)).domDomCongr e.symm).toLinearMap
    (fun i ↦ b.replaceInputs x 0 (e i)) (.inr (.inl ()))

/-- Evaluating the linear map in the middle slot inserts its argument. -/
theorem outerLinear_apply {n : ℕ} (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : Fin n → Q.ambient) (z : Q.ambient) :
    m.outerLinear X b x z = m.extend (b.outerPath X) (b.replaceInputs x z) := by
  classical
  simp only [outerLinear, MultilinearMap.toLinearMap_apply, MultilinearMap.domDomCongr_apply,
    AInfinityBlock.replaceInputs_eq, Equiv.symm_apply_apply]
  congr 1
  funext i
  rw [AInfinityBlock.replaceInputs_eq]
  rcases (Fin.oneSlotEquiv b.start b.tail).symm i with j | (⟨⟩ | j) <;> simp

/-- The complete unsigned quadratic expression on a path, including all curvature insertions.
It is multilinear in the original inputs, including for nullary inner operations. -/
@[expose]
def stasheff {n : ℕ} (X : Fin (n + 1) → O) :
    MultilinearMap (RingHom.id R) (fun i : Fin n ↦ Q.hom (X i.castSucc) (X i.succ)) Q.ambient :=
  (∑ b : AInfinityBlock n, m.insertion X b).compLinearMap
    fun i ↦ Q.ι (X i.castSucc) (X i.succ)

/-- Expand the Stasheff expression as a sum over all inserted blocks. -/
theorem stasheff_apply {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    m.stasheff X x =
      ∑ b : AInfinityBlock n, m.insertion X b
        (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)) := by
  simp only [stasheff, MultilinearMap.compLinearMap_apply, sum_apply]

/-- The parity constraint on the operations, on each tuple of homogeneous inputs. -/
@[expose]
def RespectsGrading : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O) (d : Fin n → ZMod 2)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)),
    (∀ i, x i ∈ (Q.grading (X i.castSucc) (X i.succ)).piece (d i)) →
      m n X x ∈ (Q.grading (X 0) (X (Fin.last n))).piece ((∑ i, d i) + (2 - n : ZMod 2))

/-- The arity-zero operation at the given object. -/
@[expose]
def curvature (X : O) : Q.hom X X :=
  m 0 ![X] (fun i ↦ i.elim0)

/-- The arity-one operation, regarded as a linear map between total Hom modules. -/
def differential (X Y : O) : Q.hom X Y →ₗ[R] Q.hom X Y :=
  (m 1 ![X, Y]).curryRight (fun i ↦ i.elim0)

/-- Binary composition, with the first morphism applied first. -/
def comp (X Y Z : O) : Q.hom X Y →ₗ[R] Q.hom Y Z →ₗ[R] Q.hom X Z where
  toFun f := ((m 2 ![X, Y, Z]).curryLeft f).curryRight (fun i ↦ i.elim0)
  map_add' f g :=
    congrArg (fun F ↦ F.curryRight (fun i ↦ i.elim0))
      ((m 2 ![X, Y, Z]).curryLeft.map_add f g)
  map_smul' r f :=
    congrArg (fun F ↦ F.curryRight (fun i ↦ i.elim0))
      ((m 2 ![X, Y, Z]).curryLeft.map_smul r f)

/-- The ternary operation, evaluated on a path of three morphisms. -/
def ternary {W X Y Z : O} (f : Q.hom W X) (g : Q.hom X Y) (h : Q.hom Y Z) : Q.hom W Z :=
  (((m 3 ![W, X, Y, Z]).curryLeft f).curryLeft g).curryRight (fun i ↦ i.elim0) h

/-- On included inputs, the arity-zero operation is the included cochain result. -/
@[simp]
theorem extend_zero (X : O) : m.extend ![X] ![] = Q.ι X X (m.curvature X) := by
  rw [extend_apply, curvature]
  congr 1
  exact MultilinearMap.congr_arg _ (Subsingleton.elim _ _)

/-- On included inputs, the arity-one operation is the included cochain result. -/
@[simp]
theorem extend_one (X Y : O) (f : Q.hom X Y) :
    m.extend ![X, Y] ![Q.ι X Y f] = Q.ι X Y (m.differential X Y f) := by
  let x : ∀ i : Fin 1, Q.hom (![X, Y] i.castSucc) (![X, Y] i.succ) :=
    Fin.snoc (fun j ↦ j.elim0) f
  have he : ![Q.ι X Y f] =
      fun i : Fin 1 ↦ Q.ι (![X, Y] i.castSucc) (![X, Y] i.succ) (x i) := by
    funext i
    fin_cases i
    rfl
  rw [he]
  exact m.extend_included ![X, Y] x

/-- On included inputs, the arity-two operation is the included cochain result. -/
@[simp]
theorem extend_two (X Y Z : O) (f : Q.hom X Y) (g : Q.hom Y Z) :
    m.extend ![X, Y, Z] ![Q.ι X Y f, Q.ι Y Z g] = Q.ι X Z (m.comp X Y Z f g) := by
  let x : ∀ i : Fin 2, Q.hom (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) :=
    Fin.cons f (Fin.snoc (fun j ↦ j.elim0) g)
  have he : ![Q.ι X Y f, Q.ι Y Z g] =
      fun i : Fin 2 ↦ Q.ι (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) (x i) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact m.extend_included ![X, Y, Z] x

/-- On included inputs, the arity-three operation is the included cochain result. -/
@[simp]
theorem extend_three (W X Y Z : O) (f : Q.hom W X) (g : Q.hom X Y) (h : Q.hom Y Z) :
    m.extend ![W, X, Y, Z] ![Q.ι W X f, Q.ι X Y g, Q.ι Y Z h] =
      Q.ι W Z (m.ternary f g h) := by
  let x : ∀ i : Fin 3, Q.hom (![W, X, Y, Z] i.castSucc) (![W, X, Y, Z] i.succ) :=
    Fin.cons f (Fin.cons g (Fin.snoc (fun j ↦ j.elim0) h))
  have he : ![Q.ι W X f, Q.ι X Y g, Q.ι Y Z h] =
      fun i : Fin 3 ↦ Q.ι (![W, X, Y, Z] i.castSucc) (![W, X, Y, Z] i.succ) (x i) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact m.extend_included ![W, X, Y, Z] x

end ParityLinearQuiver.Operations

/-- A curved parity-graded A∞ category in characteristic two, with all arities included. -/
structure CurvedAInfinityCategory {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
    (Q : ParityLinearQuiver.{u, v, w} R O) where
  /-- The operations on composable paths, including the nullary operation at each object. -/
  m : Q.Operations
  /-- Each operation has the prescribed parity. -/
  respectsGrading : m.RespectsGrading
  /-- The curved Stasheff identity in every arity. -/
  stasheff (n : ℕ) (X : Fin (n + 1) → O) : m.stasheff X = 0


namespace ParityLinearQuiver.Operations

variable {R : Type w} [CommRing R] {O : Type u} {Q : ParityLinearQuiver R O}
  (m : Q.Operations)

/-- The uncurved quadratic expression, summing only over positive-length blocks. -/
def positiveStasheff {n : ℕ} (X : Fin (n + 1) → O) (x : Fin n → Q.ambient) : Q.ambient :=
  ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1), m.insertion X ⟨s.succ, p⟩ x

private theorem insertion_zero_length {n : ℕ} (X : Fin (n + 1) → O)
    (x : Fin n → Q.ambient) (p : Fin (n - ((0 : Fin (n + 1)) : ℕ) + 1))
    (hc : ∀ Y, m.curvature Y = 0) :
    m.insertion X ⟨0, p⟩ x = 0 := by
  let b : AInfinityBlock n := ⟨0, p⟩
  let Y := X ⟨p, by simpa using p.isLt⟩
  have h : b.innerPath X = ![Y] := by
    funext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hx : b.innerInputs x = ![] := by
    funext i
    exact Fin.elim0 i
  have h' : m.extend (b.innerPath X) (b.innerInputs x) = Q.ι Y Y (m.curvature Y) := by
    change (m.extend (n := 0) (b.innerPath X)) (b.innerInputs x) = _
    rw [h, hx, extend_zero]
  change m.insertion X b x = 0
  rw [insertion_apply, ← outerLinear_apply, h', hc, map_zero, map_zero]

/-- With vanishing curvature the curved quadratic expression is the positive-arity one. -/
theorem stasheff_eq_positive {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) (hc : ∀ Y, m.curvature Y = 0) :
    m.stasheff X x = m.positiveStasheff X (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)) := by
  rw [stasheff_apply, Fintype.sum_sigma, Fin.sum_univ_succ, positiveStasheff]
  rw [Finset.sum_eq_zero fun p _ ↦ m.insertion_zero_length X _ p hc, zero_add]

private theorem insertion_eq {n : ℕ} {X : Fin (n + 1) → O} {b : AInfinityBlock n}
    {x : Fin n → Q.ambient} {I : Fin (b.length + 1) → O} {J : Fin (b.outerArity + 1) → O}
    {y : Fin b.length → Q.ambient} {z : Q.ambient → Fin b.outerArity → Q.ambient}
    (hi : b.innerPath X = I) (hj : b.outerPath X = J)
    (hy : b.innerInputs x = y) (hz : ∀ a, b.replaceInputs x a = z a) :
    m.insertion X b x = m.extend J (z (m.extend I y)) := by
  rw [insertion_apply, hi, hj, hy, hz]

private theorem sum_insertions_zero (Z : O) :
    (∑ b : AInfinityBlock 0, m.insertion ![Z] b ![]) =
      m.extend ![Z, Z] ![(m.extend ![Z] ![])] := by
  have h00 : m.insertion ![Z] ⟨0, 0⟩ ![] =
      m.extend ![Z, Z] ![(m.extend ![Z] ![])] := by
    refine m.insertion_eq (n := 0) (b := ⟨0, 0⟩)
      (I := ![Z]) (J := ![Z, Z]) (y := ![])
      (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have row0 : (∑ p : Fin 1, m.insertion ![Z] ⟨0, p⟩ ![]) =
      m.extend ![Z, Z] ![(m.extend ![Z] ![])] := by
    rw [Fin.sum_univ_one]
    exact h00
  rw [Fintype.sum_sigma]
  rw [Fin.sum_univ_one]
  exact row0

private theorem sum_insertions_one (Y Z : O) (f : Q.ambient) :
    (∑ b : AInfinityBlock 1, m.insertion ![Y, Z] b ![f]) =
      m.extend ![Y, Y, Z] ![(m.extend ![Y] ![]), f] +
      m.extend ![Y, Z, Z] ![f, (m.extend ![Z] ![])] +
      m.extend ![Y, Z] ![(m.extend ![Y, Z] ![f])] := by
  have h00 : m.insertion ![Y, Z] ⟨0, 0⟩ ![f] =
      m.extend ![Y, Y, Z] ![(m.extend ![Y] ![]), f] := by
    refine m.insertion_eq (n := 1) (b := ⟨0, 0⟩)
      (I := ![Y]) (J := ![Y, Y, Z]) (y := ![])
      (z := fun a ↦ ![a, f]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h01 : m.insertion ![Y, Z] ⟨0, 1⟩ ![f] =
      m.extend ![Y, Z, Z] ![f, (m.extend ![Z] ![])] := by
    refine m.insertion_eq (n := 1) (b := ⟨0, 1⟩)
      (I := ![Z]) (J := ![Y, Z, Z]) (y := ![])
      (z := fun a ↦ ![f, a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h10 : m.insertion ![Y, Z] ⟨1, 0⟩ ![f] =
      m.extend ![Y, Z] ![(m.extend ![Y, Z] ![f])] := by
    refine m.insertion_eq (n := 1) (b := ⟨1, 0⟩)
      (I := ![Y, Z]) (J := ![Y, Z]) (y := ![f])
      (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have row0 : (∑ p : Fin 2, m.insertion ![Y, Z] ⟨0, p⟩ ![f]) =
      m.extend ![Y, Y, Z] ![(m.extend ![Y] ![]), f] +
      m.extend ![Y, Z, Z] ![f, (m.extend ![Z] ![])] := by
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (h00) h01
  have row1 : (∑ p : Fin 1, m.insertion ![Y, Z] ⟨1, p⟩ ![f]) =
      m.extend ![Y, Z] ![(m.extend ![Y, Z] ![f])] := by
    rw [Fin.sum_univ_one]
    exact h10
  rw [Fintype.sum_sigma]
  rw [Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (row0) row1

private theorem positive_two (X Y Z : O) (f g : Q.ambient) :
    m.positiveStasheff ![X, Y, Z] ![f, g] =
      m.extend ![X, Y, Z] ![(m.extend ![X, Y] ![f]), g] +
      m.extend ![X, Y, Z] ![f, (m.extend ![Y, Z] ![g])] +
      m.extend ![X, Z] ![(m.extend ![X, Y, Z] ![f, g])] := by
  have h10 : m.insertion ![X, Y, Z] ⟨1, 0⟩ ![f, g] =
      m.extend ![X, Y, Z] ![(m.extend ![X, Y] ![f]), g] := by
    refine m.insertion_eq (n := 2) (b := ⟨1, 0⟩)
      (I := ![X, Y]) (J := ![X, Y, Z]) (y := ![f])
      (z := fun a ↦ ![a, g]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h11 : m.insertion ![X, Y, Z] ⟨1, 1⟩ ![f, g] =
      m.extend ![X, Y, Z] ![f, (m.extend ![Y, Z] ![g])] := by
    refine m.insertion_eq (n := 2) (b := ⟨1, 1⟩)
      (I := ![Y, Z]) (J := ![X, Y, Z]) (y := ![g])
      (z := fun a ↦ ![f, a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h20 : m.insertion ![X, Y, Z] ⟨2, 0⟩ ![f, g] =
      m.extend ![X, Z] ![(m.extend ![X, Y, Z] ![f, g])] := by
    refine m.insertion_eq (n := 2) (b := ⟨2, 0⟩)
      (I := ![X, Y, Z]) (J := ![X, Z]) (y := ![f, g])
      (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have row1 : (∑ p : Fin 2, m.insertion ![X, Y, Z] ⟨1, p⟩ ![f, g]) =
      m.extend ![X, Y, Z] ![(m.extend ![X, Y] ![f]), g] +
      m.extend ![X, Y, Z] ![f, (m.extend ![Y, Z] ![g])] := by
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (h10) h11
  have row2 : (∑ p : Fin 1, m.insertion ![X, Y, Z] ⟨2, p⟩ ![f, g]) =
      m.extend ![X, Z] ![(m.extend ![X, Y, Z] ![f, g])] := by
    rw [Fin.sum_univ_one]
    exact h20
  unfold positiveStasheff
  rw [Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (row1) row2

private theorem positive_three (W X Y Z : O) (f g h : Q.ambient) :
    m.positiveStasheff ![W, X, Y, Z] ![f, g, h] =
      m.extend ![W, X, Y, Z] ![(m.extend ![W, X] ![f]), g, h] +
      m.extend ![W, X, Y, Z] ![f, (m.extend ![X, Y] ![g]), h] +
      m.extend ![W, X, Y, Z] ![f, g, (m.extend ![Y, Z] ![h])] +
      m.extend ![W, Y, Z] ![(m.extend ![W, X, Y] ![f, g]), h] +
      m.extend ![W, X, Z] ![f, (m.extend ![X, Y, Z] ![g, h])] +
      m.extend ![W, Z] ![(m.extend ![W, X, Y, Z] ![f, g, h])] := by
  have h10 : m.insertion ![W, X, Y, Z] ⟨1, 0⟩ ![f, g, h] =
      m.extend ![W, X, Y, Z] ![(m.extend ![W, X] ![f]), g, h] := by
    refine m.insertion_eq (n := 3) (b := ⟨1, 0⟩)
      (I := ![W, X]) (J := ![W, X, Y, Z]) (y := ![f])
      (z := fun a ↦ ![a, g, h]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h11 : m.insertion ![W, X, Y, Z] ⟨1, 1⟩ ![f, g, h] =
      m.extend ![W, X, Y, Z] ![f, (m.extend ![X, Y] ![g]), h] := by
    refine m.insertion_eq (n := 3) (b := ⟨1, 1⟩)
      (I := ![X, Y]) (J := ![W, X, Y, Z]) (y := ![g])
      (z := fun a ↦ ![f, a, h]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h12 : m.insertion ![W, X, Y, Z] ⟨1, 2⟩ ![f, g, h] =
      m.extend ![W, X, Y, Z] ![f, g, (m.extend ![Y, Z] ![h])] := by
    refine m.insertion_eq (n := 3) (b := ⟨1, 2⟩)
      (I := ![Y, Z]) (J := ![W, X, Y, Z]) (y := ![h])
      (z := fun a ↦ ![f, g, a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h20 : m.insertion ![W, X, Y, Z] ⟨2, 0⟩ ![f, g, h] =
      m.extend ![W, Y, Z] ![(m.extend ![W, X, Y] ![f, g]), h] := by
    refine m.insertion_eq (n := 3) (b := ⟨2, 0⟩)
      (I := ![W, X, Y]) (J := ![W, Y, Z]) (y := ![f, g])
      (z := fun a ↦ ![a, h]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h21 : m.insertion ![W, X, Y, Z] ⟨2, 1⟩ ![f, g, h] =
      m.extend ![W, X, Z] ![f, (m.extend ![X, Y, Z] ![g, h])] := by
    refine m.insertion_eq (n := 3) (b := ⟨2, 1⟩)
      (I := ![X, Y, Z]) (J := ![W, X, Z]) (y := ![g, h])
      (z := fun a ↦ ![f, a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have h30 : m.insertion ![W, X, Y, Z] ⟨3, 0⟩ ![f, g, h] =
      m.extend ![W, Z] ![(m.extend ![W, X, Y, Z] ![f, g, h])] := by
    refine m.insertion_eq (n := 3) (b := ⟨3, 0⟩)
      (I := ![W, X, Y, Z]) (J := ![W, Z]) (y := ![f, g, h])
      (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext i
      fin_cases i <;> rfl
  have row1 : (∑ p : Fin 3, m.insertion ![W, X, Y, Z] ⟨1, p⟩ ![f, g, h]) =
      m.extend ![W, X, Y, Z] ![(m.extend ![W, X] ![f]), g, h] +
      m.extend ![W, X, Y, Z] ![f, (m.extend ![X, Y] ![g]), h] +
      m.extend ![W, X, Y, Z] ![f, g, (m.extend ![Y, Z] ![h])] := by
    rw [Fin.sum_univ_three]
    simpa only [add_assoc] using congrArg₂ (· + ·) (congrArg₂ (· + ·) (h10) h11) h12
  have row2 : (∑ p : Fin 2, m.insertion ![W, X, Y, Z] ⟨2, p⟩ ![f, g, h]) =
      m.extend ![W, Y, Z] ![(m.extend ![W, X, Y] ![f, g]), h] +
      m.extend ![W, X, Z] ![f, (m.extend ![X, Y, Z] ![g, h])] := by
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (h20) h21
  have row3 : (∑ p : Fin 1, m.insertion ![W, X, Y, Z] ⟨3, p⟩ ![f, g, h]) =
      m.extend ![W, Z] ![(m.extend ![W, X, Y, Z] ![f, g, h])] := by
    rw [Fin.sum_univ_one]
    exact h30
  unfold positiveStasheff
  rw [Fin.sum_univ_three]
  have he := congrArg₂ (· + ·) (congrArg₂ (· + ·) row1 row2) row3
  simp only [add_assoc] at he ⊢
  exact he

end ParityLinearQuiver.Operations


namespace ParityLinearQuiver

variable {R : Type w} [CommRing R] {O : Type u} (Q : ParityLinearQuiver R O)

/-- Inclusions into the ambient computation module are injective. -/
theorem inclusion_injective (X Y : O) : Function.Injective (Q.ι X Y) :=
  (show Function.LeftInverse (Q.π X Y) (Q.ι X Y) from Q.π_ι X Y).injective

end ParityLinearQuiver

namespace CurvedAInfinityCategory

variable {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} R O} (C : CurvedAInfinityCategory Q)

/-- Pull back a curved category along a map on objects, keeping all operations on their paths. -/
@[expose]
def pullback {O' : Type u} (f : O' → O) : CurvedAInfinityCategory (Q.pullback f) where
  m := C.m.pullback f
  respectsGrading := by
    intro n X d x hx
    exact C.respectsGrading n (f ∘ X) d x hx
  stasheff n X := C.stasheff n (f ∘ X)

/-- Curvature has even parity. -/
theorem curvature_mem_grade (X : O) : C.m.curvature X ∈ (Q.grading X X).piece 0 := by
  have h := C.respectsGrading 0 ![X] (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  change C.m.curvature X ∈
    (Q.grading X X).piece ((∑ i : Fin 0, (i.elim0 : ZMod 2)) + (2 - (0 : ℕ) : ZMod 2)) at h
  rwa [Finset.univ_eq_empty, Finset.sum_empty, zero_add, show (2 - (0 : ℕ) : ZMod 2) = 0 by decide]
    at h

/-- The differential has odd parity. -/
theorem differential_mem_grade (X Y : O) {p : ZMod 2} {f : Q.hom X Y}
    (hf : f ∈ (Q.grading X Y).piece p) :
    C.m.differential X Y f ∈ (Q.grading X Y).piece (p + 1) := by
  have h := C.respectsGrading 1 ![X, Y] ![p] (Fin.snoc (fun i ↦ i.elim0) f) (by
    intro i
    fin_cases i
    exact hf)
  have hp : (∑ i : Fin 1, ![p] i) + (2 - (1 : ℕ) : ZMod 2) = p + 1 := by
    rw [Fin.sum_univ_one]
    rfl
  change C.m.differential X Y f ∈
    (Q.grading X Y).piece ((∑ i : Fin 1, ![p] i) + (2 - (1 : ℕ) : ZMod 2)) at h
  rw [hp] at h
  exact h

/-- The binary operation preserves the sum of the input parities. -/
theorem comp_mem_grade (X Y Z : O) {p q : ZMod 2} {f : Q.hom X Y} {g : Q.hom Y Z}
    (hf : f ∈ (Q.grading X Y).piece p) (hg : g ∈ (Q.grading Y Z).piece q) :
    C.m.comp X Y Z f g ∈ (Q.grading X Z).piece (p + q) := by
  have h := C.respectsGrading 2 ![X, Y, Z] ![p, q]
    (Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g)) (by
      intro i
      fin_cases i
      · exact hf
      · exact hg)
  have hp : (∑ i : Fin 2, ![p, q] i) + (2 - (2 : ℕ) : ZMod 2) = p + q := by
    rw [Fin.sum_univ_two]
    change (p + q) + (2 - (2 : ℕ) : ZMod 2) = p + q
    simp
  change C.m.comp X Y Z f g ∈
    (Q.grading X Z).piece ((∑ i : Fin 2, ![p, q] i) + (2 - (2 : ℕ) : ZMod 2)) at h
  rw [hp] at h
  exact h

/-- The arity-zero Stasheff identity says that the curvature is closed. -/
theorem differential_curvature (X : O) :
    C.m.differential X X (C.m.curvature X) = 0 := by
  have h := DFunLike.congr_fun (C.stasheff 0 ![X]) (fun i ↦ i.elim0)
  rw [ParityLinearQuiver.Operations.stasheff_apply] at h
  have he : (fun i : Fin 0 ↦ Q.ι (![X] i.castSucc) (![X] i.succ) (i.elim0)) = ![] :=
    Subsingleton.elim _ _
  change (∑ b, C.m.insertion ![X] b (fun i ↦
    Q.ι (![X] i.castSucc) (![X] i.succ) (i.elim0))) = 0 at h
  rw [he, C.m.sum_insertions_zero] at h
  apply Q.inclusion_injective X X
  simpa only [ParityLinearQuiver.Operations.extend_zero,
    ParityLinearQuiver.Operations.extend_one, map_zero] using h

/-- The arity-one identity expresses the square of the unary operation in terms of the two
boundary curvatures. -/
theorem differential_square (X Y : O) (f : Q.hom X Y) :
    C.m.differential X Y (C.m.differential X Y f) +
      C.m.comp X X Y (C.m.curvature X) f + C.m.comp X Y Y f (C.m.curvature Y) = 0 := by
  let a : ∀ i : Fin 1, Q.hom (![X, Y] i.castSucc) (![X, Y] i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) f
  have h := DFunLike.congr_fun (C.stasheff 1 ![X, Y]) a
  rw [ParityLinearQuiver.Operations.stasheff_apply] at h
  have ha : (fun i : Fin 1 ↦ Q.ι (![X, Y] i.castSucc) (![X, Y] i.succ) (a i)) =
      ![Q.ι X Y f] := by
    funext i
    fin_cases i
    rfl
  rw [ha, C.m.sum_insertions_one] at h
  apply Q.inclusion_injective X Y
  simpa only [ParityLinearQuiver.Operations.extend_zero, ParityLinearQuiver.Operations.extend_one,
    ParityLinearQuiver.Operations.extend_two, ← map_add, zero_apply, map_zero,
    add_assoc, add_left_comm, add_comm] using h

/-- The unary operation squares to zero between any two curvature-zero objects. -/
theorem differential_sq_zero (X Y : O) (hX : C.m.curvature X = 0) (hY : C.m.curvature Y = 0) :
    C.m.differential X Y ∘ₗ C.m.differential X Y = 0 := by
  apply LinearMap.ext
  intro f
  simpa [hX, hY] using C.differential_square X Y f

/-- Objects at which the nullary operation vanishes. -/
abbrev CurvatureZeroObject := {X : O // C.m.curvature X = 0}

end CurvedAInfinityCategory

/-- A parity-graded A∞ category with zero nullary operation. -/
structure AInfinityCategory {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
    (Q : ParityLinearQuiver.{u, v, w} R O) extends CurvedAInfinityCategory Q where
  /-- The nullary operation vanishes at every object. -/
  curvature_zero (X : O) : m.curvature X = 0

namespace CurvedAInfinityCategory

variable {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} R O} (C : CurvedAInfinityCategory Q)

/-- The full A∞ subcategory of objects with zero curvature. -/
@[expose]
def curvatureZero : AInfinityCategory (Q.pullback (fun X : C.CurvatureZeroObject ↦ X.val)) where
  toCurvedAInfinityCategory := C.pullback Subtype.val
  curvature_zero X := by
    have h : (Subtype.val ∘ (![X] : Fin 1 → C.CurvatureZeroObject)) = ![X.val] := by
      funext i
      fin_cases i
      rfl
    have he : ((C.m.pullback Subtype.val).extend ![X]) ![] =
        C.m.extend (Subtype.val ∘ (![X] : Fin 1 → C.CurvatureZeroObject)) ![] := rfl
    rw [h] at he
    simp only [ParityLinearQuiver.Operations.extend_zero] at he
    apply Q.inclusion_injective X.val X.val
    change (Q.ι X.val X.val) ((C.m.pullback Subtype.val).curvature X) = Q.ι X.val X.val 0
    rw [← X.property]
    exact he

/-- The curvature-zero full subcategory uses the original operation on every included path. -/
theorem curvatureZero_m (n : ℕ) (X : Fin (n + 1) → C.CurvatureZeroObject) :
    C.curvatureZero.m n X = C.m n (Subtype.val ∘ X) :=
  rfl

end CurvedAInfinityCategory

namespace AInfinityCategory

variable {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} R O} (C : AInfinityCategory Q)

/-- An uncurved category satisfies the Stasheff identities using only positive-arity terms. -/
theorem positiveStasheff_eq_zero {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    C.m.positiveStasheff X (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)) = 0 := by
  rw [← C.m.stasheff_eq_positive X x C.curvature_zero, C.stasheff]
  rfl

/-- The differential on each Hom of an uncurved category is square zero. -/
theorem differential_sq (X Y : O) :
    C.m.differential X Y ∘ₗ C.m.differential X Y = 0 :=
  C.differential_sq_zero X Y (C.curvature_zero X) (C.curvature_zero Y)

private theorem eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    {a b : M} (h : a + b = 0) : a = b := by
  have hb : b + b = 0 := by rw [← two_smul R b, CharTwo.two_eq_zero (R := R), zero_smul]
  have he := congrArg (· + b) h
  simpa only [add_assoc, hb, add_zero, zero_add] using he

/-- The binary operation obeys the Leibniz identity, with signs trivial in characteristic two. -/
theorem differential_comp (X Y Z : O) (f : Q.hom X Y) (g : Q.hom Y Z) :
    C.m.differential X Z (C.m.comp X Y Z f g) =
      C.m.comp X Y Z (C.m.differential X Y f) g + C.m.comp X Y Z f (C.m.differential Y Z g) := by
  let a : ∀ i : Fin 2, Q.hom (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) :=
    Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g)
  have h := C.positiveStasheff_eq_zero ![X, Y, Z] a
  have ha : (fun i : Fin 2 ↦ Q.ι (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) (a i)) =
      ![Q.ι X Y f, Q.ι Y Z g] := by
    funext i
    fin_cases i <;> rfl
  rw [ha, C.m.positive_two] at h
  apply eq_of_add_eq_zero (R := R)
  apply Q.inclusion_injective X Z
  simpa only [ParityLinearQuiver.Operations.extend_one, ParityLinearQuiver.Operations.extend_two,
    ← map_add, map_zero, add_assoc, add_left_comm, add_comm] using h

/-- The associator on closed morphisms is the differential of the ternary operation. -/
theorem comp_assoc_on_cycles {W X Y Z : O} {f : Q.hom W X} {g : Q.hom X Y} {h : Q.hom Y Z}
    (hf : C.m.differential W X f = 0) (hg : C.m.differential X Y g = 0)
    (hh : C.m.differential Y Z h = 0) :
    C.m.comp W Y Z (C.m.comp W X Y f g) h + C.m.comp W X Z f (C.m.comp X Y Z g h) =
      C.m.differential W Z (C.m.ternary f g h) := by
  let a : ∀ i : Fin 3, Q.hom (![W, X, Y, Z] i.castSucc) (![W, X, Y, Z] i.succ) :=
    Fin.cons f (Fin.cons g (Fin.snoc (fun i ↦ i.elim0) h))
  have hs := C.positiveStasheff_eq_zero ![W, X, Y, Z] a
  have ha : (fun i : Fin 3 ↦ Q.ι (![W, X, Y, Z] i.castSucc) (![W, X, Y, Z] i.succ) (a i)) =
      ![Q.ι W X f, Q.ι X Y g, Q.ι Y Z h] := by
    funext i
    fin_cases i <;> rfl
  rw [ha, C.m.positive_three] at hs
  simp only [ParityLinearQuiver.Operations.extend_one, ParityLinearQuiver.Operations.extend_two,
    ParityLinearQuiver.Operations.extend_three, hf, hg, hh] at hs
  have h₀ :
      C.m.ternary (0 : Q.hom W X) g h = 0 ∧
      C.m.ternary f (0 : Q.hom X Y) h = 0 ∧
      C.m.ternary f g (0 : Q.hom Y Z) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · change (C.m 3 ![W, X, Y, Z])
        (Fin.cons 0 (Fin.cons g (Fin.snoc (fun i ↦ i.elim0) h))) = 0
      exact (C.m 3 ![W, X, Y, Z]).map_coord_zero 0 rfl
    · change (C.m 3 ![W, X, Y, Z])
        (Fin.cons f (Fin.cons 0 (Fin.snoc (fun i ↦ i.elim0) h))) = 0
      exact (C.m 3 ![W, X, Y, Z]).map_coord_zero 1 rfl
    · change (C.m 3 ![W, X, Y, Z])
        (Fin.cons f (Fin.cons g (Fin.snoc (fun i ↦ i.elim0) 0))) = 0
      exact (C.m 3 ![W, X, Y, Z]).map_coord_zero 2 rfl
  rw [h₀.1, h₀.2.1, h₀.2.2] at hs
  apply eq_of_add_eq_zero (R := R)
  apply Q.inclusion_injective W Z
  simpa only [← map_add, map_zero, zero_add, add_assoc] using hs

end AInfinityCategory

end JainFirst
