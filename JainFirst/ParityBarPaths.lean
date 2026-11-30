module

public import JainFirst.CurvedAInfinity
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coderivation
import all JainFirst.CurvedAInfinity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
# Bar differentials on labelled paths in characteristic two

A finite set of labels keeps distinct occurrences of an object separate in the tensor
coalgebra. The bar coderivation on the sum of the labelled Hom modules collapses consecutive
blocks in a composable path. Its square on paths follows from the local Stasheff equations
and the co-Leibniz rule.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open TauCeti ReducedTensorWords

namespace JainFirst.AInfinityCategory.BarPaths

universe u v w i

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  {I : Type i} [Fintype I] [DecidableEq I] (label : I → O)

/-- The Hom module of an edge whose endpoints are tagged by labels. -/
abbrev EdgeHom (e : I × I) : Type v := Q.hom (label e.1) (label e.2)

/-- The ambient module of labelled edges. -/
abbrev Edges := ∀ e : I × I, EdgeHom (Q := Q) label e

/-- Include a tagged edge as one coordinate of the ambient module. -/
def edgeIn (e : I × I) : EdgeHom (Q := Q) label e →ₗ[K] Edges (Q := Q) label :=
  LinearMap.single K (EdgeHom (Q := Q) label) e

/-- The two labels of the edge at a position in a path. -/
abbrev edge {n : ℕ} (p : Fin (n + 1) → I) (j : Fin n) : I × I :=
  (p j.castSucc, p j.succ)

/-- Cochains along a tagged composable path. -/
abbrev Tuple {n : ℕ} (p : Fin (n + 1) → I) :=
  ∀ j : Fin n, EdgeHom (Q := Q) label (edge p j)

/-- The cochains of a path, each included into its edge coordinate. -/
def letters {n : ℕ} (p : Fin (n + 1) → I) (x : Tuple (Q := Q) label p) :
    Fin n → Edges (Q := Q) label :=
  fun j ↦ edgeIn label (edge p j) (x j)

/-- The tensor word given by the included cochains of a nonempty path. -/
def word {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → I) (x : Tuple (Q := Q) label p) :
    ReducedTensorWords K (Edges (Q := Q) label) :=
  ReducedTensorWords.of K _ ⟨n, hn⟩ (PiTensorProduct.tprod K (letters label p x))

omit [CharP K 2] [Fintype I] in
/-- The single cochain of a length-one path gives a single letter in the bar coalgebra. -/
theorem word_one (p : Fin 2 → I) (x : Tuple (Q := Q) label p) :
    word label Nat.zero_lt_one p x =
      ofLetter K _ (edgeIn label (p 0, p (Fin.last 1)) (x 0)) := by
  rw [word, of_tprod_eq_subword K Nat.zero_lt_one, subword_one K _ _ (by decide)]
  rfl

private def totalOperation (n : ℕ) :
    MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ Edges (Q := Q) label)
      (Edges (Q := Q) label) :=
  ∑ p : Fin (n + 1) → I,
    (edgeIn label (p 0, p (Fin.last n))).compMultilinearMap
      ((C.m n (label ∘ p)).compLinearMap fun j ↦ LinearMap.proj (edge p j))

omit [Fintype I] [DecidableEq I] in
private theorem path_eq_of_edges_eq {n : ℕ} (hn : 0 < n) {p q : Fin (n + 1) → I}
    (h : ∀ j : Fin n, edge p j = edge q j) : p = q := by
  funext j
  refine Fin.cases ?_ (fun k ↦ congrArg Prod.snd (h k)) j
  exact congrArg Prod.fst (h ⟨0, hn⟩)

private theorem totalOperation_letters {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) :
    totalOperation C label n (letters label p x) =
      edgeIn label (p 0, p (Fin.last n)) (C.m n (label ∘ p) x) := by
  classical
  simp only [totalOperation, sum_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply]
  rw [Finset.sum_eq_single p]
  · congr 1
    apply MultilinearMap.congr_arg
    funext j
    simp [letters, edgeIn, LinearMap.proj_apply]
  · intro q _ hq
    have h : ∃ j : Fin n, edge q j ≠ edge p j := by
      by_contra! he
      exact hq (path_eq_of_edges_eq hn he)
    obtain ⟨j, hj⟩ := h
    rw [(C.m n (label ∘ q)).map_coord_zero j, map_zero]
    simp [letters, edgeIn, LinearMap.proj_apply, Pi.single_eq_of_ne hj]
  · simp

/-- The Taylor map applies the operation along each compatible path and retains its end labels. -/
def taylor : ReducedTensorWords K (Edges (Q := Q) label) →ₗ[K] Edges (Q := Q) label :=
  DirectSum.toModule K _ _ fun n ↦ PiTensorProduct.lift (totalOperation C label n.1)

/-- The Taylor map is the original operation on the cochains of a composable path. -/
theorem taylor_word {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) :
    taylor C label (word label hn p x) =
      edgeIn label (p 0, p (Fin.last n)) (C.m n (label ∘ p) x) := by
  rw [word, ReducedTensorWords.of_def, taylor, DirectSum.toModule_lof, PiTensorProduct.lift.tprod]
  exact totalOperation_letters C label hn p x

/-- The unsigned bar coderivation of the labelled Taylor map. -/
def differential : Module.End K (ReducedTensorWords K (Edges (Q := Q) label)) :=
  ReducedTensorWords.coderiv K (taylor C label)

/-- On a single letter only the unary Taylor component contributes to the differential. -/
theorem differential_letter (a : Edges (Q := Q) label) :
    differential C label (ofLetter K _ a) =
      ofLetter K _ (taylor C label (ofLetter K _ a)) := by
  have h := (isCoderivation_coderiv K (taylor C label)).deconcatenation_apply
    (ofLetter K _ a)
  simp only [deconcatenation_ofLetter, map_zero, add_zero] at h
  apply eq_of_deconcatenation_eq_of_letter_eq K _
  · rw [deconcatenation_ofLetter]
    exact h
  · rw [differential, letter_coderiv_apply, letter_ofLetter]

/-- Nonempty blocks, indexed by their length minus one and their starting position. -/
abbrev PositiveBlock (n : ℕ) :=
  Σ s : Fin n, Fin (n - s.succ.val + 1)

/-- Regard a nonempty block as a block in the local Stasheff identity. -/
def PositiveBlock.toBlock {n : ℕ} (s : PositiveBlock n) : AInfinityBlock n := ⟨s.1.succ, s.2⟩

omit [CharP K 2] [Fintype I] in
/-- A nonempty block of a tagged path, included as a tensor word. -/
theorem subword_eq_word {n : ℕ} (p : Fin (n + 1) → I) (x : Tuple (Q := Q) label p)
    (b : AInfinityBlock n) (hb : 0 < b.length) :
    ReducedTensorWords.subword K (letters label p x) b.start b.length =
      word label hb (b.innerPath p)
        (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x) := by
  rw [ReducedTensorWords.subword_eq_of_tprod _ _ hb (by have := b.arity; omega), word]
  congr 1
  apply MultilinearMap.congr_arg
  exact (b.map_innerTuple p (fun a c ↦ edgeIn label (a, c)) x).symm

omit [CharP K 2] [Fintype I] in
private theorem splice_eq_word {n : ℕ} (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) (b : AInfinityBlock n) (hb : 0 < b.length)
    (y : Q.hom (label (b.innerPath p 0)) (label (b.innerPath p (Fin.last b.length)))) :
    ReducedTensorWords.splice K (letters label p x) 0 n b.start b.length
        (edgeIn label (b.innerPath p 0, b.innerPath p (Fin.last b.length)) y) =
      word label (by dsimp [AInfinityBlock.outerArity]; omega)
        (b.outerPath p)
        (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x y) := by
  have ha := b.arity
  rw [ReducedTensorWords.splice_eq_of_tprod _ _ _ hb (by omega) (by omega), word]
  refine ReducedTensorWords.of_tprod_congr K _ _ (by dsimp [AInfinityBlock.outerArity]; omega)
    fun j ↦ ?_
  rw [show letters label (b.outerPath p)
      (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x y) =
      b.replaceInputs (letters label p x)
        (edgeIn label (b.innerPath p 0, b.innerPath p (Fin.last b.length)) y) from
    b.map_replaceTuple p (fun a c ↦ edgeIn label (a, c)) x y]
  simp only [AInfinityBlock.replaceInputs, Fin.val_cast, Nat.zero_add]

private theorem sum_blocks {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (hf : ∀ p d, ¬ (0 < d ∧ p + d ≤ n) → f p d = 0) :
    (∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1), f p d) =
      ∑ s : PositiveBlock n, f s.2.val s.1.succ.val := by
  rw [Finset.sum_comm, Finset.sum_range_succ', Fintype.sum_sigma]
  have hz : (∑ p ∈ Finset.range n, f p 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ hf p 0 (by omega)
  rw [hz, add_zero]
  calc
    _ = ∑ d ∈ Finset.range n, ∑ p ∈ Finset.range (n - (d + 1) + 1), f p (d + 1) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      refine (Finset.sum_subset ?_ ?_).symm
      · exact Finset.range_mono (by omega)
      · intro p hp hp'
        simp only [Finset.mem_range] at hp hp'
        exact hf p (d + 1) (by omega)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ ↦ (Fin.sum_univ_eq_sum_range
        (fun p ↦ f p (d.val + 1)) (n - (d.val + 1) + 1)).symm

/-- The labelled bar differential is the sum of local collapses of all positive blocks. -/
theorem differential_word {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) :
    differential C label (word label hn p x) =
      ∑ s : PositiveBlock n,
        let b := s.toBlock
        word label (by dsimp [AInfinityBlock.outerArity]; omega)
          (b.outerPath p)
          (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x
            (C.m b.length (label ∘ b.innerPath p)
              (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x))) := by
  rw [differential, word, of_tprod_eq_subword K hn, coderiv_subword K _ _ le_rfl,
    sum_blocks _ (fun _ _ h ↦ splice_eq_zero_of_not_fits K _ _ h)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let b := s.toBlock
  have hb : 0 < b.length := Nat.succ_pos _
  simp only [Nat.zero_add]
  change ReducedTensorWords.splice K (letters label p x) 0 n b.start b.length
    (taylor C label (ReducedTensorWords.subword K (letters label p x) b.start b.length)) = _
  rw [subword_eq_word label p x b hb, taylor_word, splice_eq_word label p x b hb]

omit [Fintype I] [DecidableEq I] in
private theorem outerOperation_eq_insertion {n : ℕ} (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) (b : AInfinityBlock n) :
    let y := C.m b.length (label ∘ b.innerPath p)
      (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x)
    Q.ι (label (b.outerPath p 0)) (label (b.outerPath p (Fin.last b.outerArity)))
        (C.m b.outerArity (label ∘ b.outerPath p)
          (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x y)) =
      C.m.insertion (label ∘ p) b
        (fun j ↦ Q.ι (label (p j.castSucc)) (label (p j.succ)) (x j)) := by
  intro y
  rw [ParityLinearQuiver.Operations.insertion_apply]
  have hi := b.map_innerTuple p (fun a c ↦ Q.ι (label a) (label c)) x
  have ho := b.map_replaceTuple p (fun a c ↦ Q.ι (label a) (label c)) x y
  change _ = C.m.extend (label ∘ b.outerPath p)
    (b.replaceInputs _ (C.m.extend (label ∘ b.innerPath p) (b.innerInputs _)))
  have he := C.m.extend_included (label ∘ b.innerPath p)
    (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x)
  dsimp only [Function.comp_apply] at he
  rw [← hi, he]
  change _ = C.m.extend (label ∘ b.outerPath p)
    (b.replaceInputs _
      (Q.ι (label (b.innerPath p 0)) (label (b.innerPath p (Fin.last b.length))) y))
  rw [← ho]
  exact (C.m.extend_included (label ∘ b.outerPath p)
    (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x y)).symm

omit [CharP K 2] [Fintype I] in
private theorem edgeIn_project {e e' : I × I} (h : e = e')
    (a : EdgeHom (Q := Q) label e) :
    edgeIn label e a =
      edgeIn label e' (Q.π (label e'.1) (label e'.2) (Q.ι (label e.1) (label e.2) a)) := by
  subst e'
  simp

/-- The letter component of the square on a composable path vanishes by Stasheff. -/
theorem taylor_differential_word {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) :
    taylor C label (differential C label (word label hn p x)) = 0 := by
  let x' : Fin n → Q.ambient := fun j ↦ Q.ι (label (p j.castSucc)) (label (p j.succ)) (x j)
  let j := (edgeIn (Q := Q) label (p 0, p (Fin.last n))) ∘ₗ
    Q.π (label (p 0)) (label (p (Fin.last n)))
  have h := C.positiveStasheff_eq_zero (label ∘ p) x
  change C.m.positiveStasheff (label ∘ p) x' = 0 at h
  rw [differential_word, ← map_zero j, ← h, ParityLinearQuiver.Operations.positiveStasheff]
  simp only [map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  let s : PositiveBlock n := ⟨d, a⟩
  let b := s.toBlock
  rw [taylor_word]
  change edgeIn label (b.outerPath p 0, b.outerPath p (Fin.last b.outerArity)) _ =
    j (C.m.insertion (label ∘ p) b x')
  rw [← outerOperation_eq_insertion C label p x b]
  exact edgeIn_project label (b.outer_endpoints p) _

private theorem add_self_eq_zero {M : Type*} [AddCommGroup M] [Module K M] (a : M) :
    a + a = 0 := by
  rw [← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul]

private theorem isCoderivation_square {M : Type*} [AddCommGroup M] [Module K M]
    {D : Module.End K (ReducedTensorWords K M)} (hD : IsCoderivation K D) :
    IsCoderivation K (D ∘ₗ D) := by
  let L := LinearMap.lTensor (ReducedTensorWords K M) D
  let R := LinearMap.rTensor (ReducedTensorWords K M) D
  have h : (L + R) ∘ₗ (L + R) =
      LinearMap.rTensor (ReducedTensorWords K M) (D ∘ₗ D) +
        LinearMap.lTensor (ReducedTensorWords K M) (D ∘ₗ D) := by
    apply TensorProduct.ext'
    intro a b
    simp only [L, R, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, map_add]
    calc
      _ = (D (D a) ⊗ₜ[K] b + a ⊗ₜ[K] D (D b)) +
          (D a ⊗ₜ[K] D b + D a ⊗ₜ[K] D b) := by abel
      _ = _ := by rw [add_self_eq_zero (K := K) (D a ⊗ₜ[K] D b), add_zero]
  rw [isCoderivation_iff] at *
  change _ ∘ₗ D = (R + L) ∘ₗ _ at hD
  rw [← LinearMap.comp_assoc, hD, LinearMap.comp_assoc, hD, ← LinearMap.comp_assoc,
    add_comm R L, h]

/-- The squared bar differential kills every word on a composable path. -/
theorem differential_square_word {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) :
    differential C label (differential C label (word label hn p x)) = 0 := by
  let D := differential C label
  have hD : IsCoderivation K D := isCoderivation_coderiv K _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply eq_of_deconcatenation_eq_of_letter_eq K _
    · have h := (isCoderivation_square hD).deconcatenation_apply (word label hn p x)
      change deconcatenation K _ ((D ∘ₗ D) (word label hn p x)) = _ at h
      simp only [LinearMap.comp_apply] at h
      rw [h, word, of_tprod_eq_subword K hn, deconcatenation_subword, map_zero,
        map_sum, map_sum]
      have shrink (a d : ℕ) (hd : 0 < d) (hsmall : d < n) (hfit : a + d ≤ n) :
          (D ∘ₗ D) (subword K (letters label p x) a d) = 0 := by
        let b : AInfinityBlock n := ⟨⟨d, by omega⟩, ⟨a, by change a < n - d + 1; omega⟩⟩
        rw [show subword K (letters label p x) a d = word label hd (b.innerPath p)
          (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x) from
          subword_eq_word label p x b hd]
        exact ih d hsmall hd (b.innerPath p)
          (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x)
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, zero_add]
      all_goals
        intro k hk
        rw [Finset.mem_Ioo] at hk
        simp only [Nat.zero_add]
        first
        | rw [LinearMap.rTensor_tmul, shrink 0 k hk.1 hk.2 (by omega),
            TensorProduct.zero_tmul]
        | rw [LinearMap.lTensor_tmul, shrink k (n - k) (by omega) (by omega) (by omega),
            TensorProduct.tmul_zero]
    · rw [map_zero]
      change letter K _ (coderiv K (taylor C label) (D (word label hn p x))) = 0
      rw [letter_coderiv_apply]
      exact taylor_differential_word C label hn p x

omit [CharP K 2] [Fintype I] [DecidableEq I] in
private theorem mem_piece_cast {e f : I × I} (h : e = f) (x : EdgeHom (Q := Q) label e)
    (d : ZMod 2) :
    cast (congrArg (EdgeHom (Q := Q) label) h) x ∈
        (Q.grading (label f.1) (label f.2)).piece d ↔
      x ∈ (Q.grading (label e.1) (label e.2)).piece d := by
  subst f
  rfl

omit [CharP K 2] [Fintype I] [DecidableEq I] in
private theorem innerTuple_mem {n : ℕ} (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) (g : Fin n → ZMod 2)
    (hx : ∀ j, x j ∈ (Q.grading (label (p j.castSucc)) (label (p j.succ))).piece (g j))
    (b : AInfinityBlock n) (j : Fin b.length) :
    b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x j ∈
      (Q.grading (label (b.innerPath p j.castSucc)) (label (b.innerPath p j.succ))).piece
        (b.innerInputs g j) := by
  rw [b.innerInputs_eq]
  exact (mem_piece_cast label (b.inner_edge p j).symm _ _).mpr (hx _)

omit [CharP K 2] [Fintype I] [DecidableEq I] in
private theorem replaceTuple_mem {n : ℕ} (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) (g : Fin n → ZMod 2)
    (hx : ∀ j, x j ∈ (Q.grading (label (p j.castSucc)) (label (p j.succ))).piece (g j))
    (b : AInfinityBlock n) {a : ZMod 2}
    (y : Q.hom (label (b.innerPath p 0)) (label (b.innerPath p (Fin.last b.length))))
    (hy : y ∈
      (Q.grading (label (b.innerPath p 0)) (label (b.innerPath p (Fin.last b.length)))).piece a)
    (j : Fin b.outerArity) :
    b.replaceTuple (H := fun r s ↦ ↑(Q.hom (label r) (label s))) p x y j ∈
      (Q.grading (label (b.outerPath p j.castSucc)) (label (b.outerPath p j.succ))).piece
        (b.replaceInputs g a j) := by
  rw [b.replaceInputs_eq]
  let k := b.outerIndex.symm j
  have h := (congrArg (AInfinityBlock.edge (b.outerPath p))
    (b.outerIndex.apply_symm_apply j)).symm.trans (b.outer_edge p k)
  apply (mem_piece_cast label h.symm _ _).mpr
  have hs (v : b.OuterSlot) :
      b.slotValue (H := fun r s ↦ ↑(Q.hom (label r) (label s))) p x y v ∈
        (Q.grading (label (b.slotEndpoints p v).1) (label (b.slotEndpoints p v).2)).piece
          (Sum.elim (fun r ↦ g (b.inputIndex (.inl r)))
            (Sum.elim (fun _ ↦ a) (fun s ↦ g (b.inputIndex (.inr (.inr s))))) v) := by
    rcases v with r | (⟨⟩ | s)
    · exact hx _
    · exact hy
    · exact hx _
  exact hs k

/-- The degrees on a shortened path, assigning the inner operation its Stasheff degree. -/
def collapsedDegrees {n : ℕ} (b : AInfinityBlock n) (g : Fin n → ZMod 2) :
    Fin b.outerArity → ZMod 2 :=
  b.replaceInputs g ((∑ j : Fin b.length, b.innerInputs g j) + (2 - b.length : ZMod 2))

omit [Fintype I] [DecidableEq I] in
/-- Collapsing a block of homogeneous arrows replaces its arrows by their homogeneous image. -/
theorem collapse_mem_piece {n : ℕ} (p : Fin (n + 1) → I)
    (x : Tuple (Q := Q) label p) (g : Fin n → ZMod 2)
    (hx : ∀ j, x j ∈ (Q.grading (label (p j.castSucc)) (label (p j.succ))).piece (g j))
    (b : AInfinityBlock n) (j : Fin b.outerArity) :
    let y := C.m b.length (label ∘ b.innerPath p)
      (b.innerTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x)
    b.replaceTuple (H := fun a c ↦ ↑(Q.hom (label a) (label c))) p x y j ∈
      (Q.grading (label (b.outerPath p j.castSucc)) (label (b.outerPath p j.succ))).piece
        (collapsedDegrees b g j) := by
  intro y
  apply replaceTuple_mem label p x g hx b y _ j
  exact C.respectsGrading b.length (label ∘ b.innerPath p)
    (b.innerInputs g) _ (innerTuple_mem label p x g hx b)

/-- The suspended parity of a word rises by one under a block collapse. -/
theorem sum_collapsedDegrees {n : ℕ} (b : AInfinityBlock n) (g : Fin n → ZMod 2) :
    (∑ j, collapsedDegrees b g j) - (b.outerArity : ZMod 2) =
      (∑ j, g j) - (n : ZMod 2) + 1 := by
  let l := ∑ j : Fin b.start, g (b.inputIndex (.inl j))
  let m := ∑ j : Fin b.length, b.innerInputs g j
  let r := ∑ j : Fin b.tail, g (b.inputIndex (.inr (.inr j)))
  have h₀ : (∑ j, g j) = l + (m + r) := by
    rw [← b.inputIndex.sum_comp]
    simp only [Fintype.sum_sum_type, l, m, r, AInfinityBlock.innerInputs_eq]
  have h₁ : (∑ j, collapsedDegrees b g j) = l + ((m + (2 - b.length : ZMod 2)) + r) := by
    rw [← (Fin.oneSlotEquiv b.start b.tail).sum_comp]
    simp only [collapsedDegrees, AInfinityBlock.replaceInputs_eq, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, l, m, r]
  have h₂ : b.outerArity + b.length = n + 1 := by
    have := b.arity
    dsimp only [AInfinityBlock.outerArity]
    omega
  have h₃ : (b.outerArity : ZMod 2) + b.length = (n : ZMod 2) + 1 := by
    rw [← Nat.cast_add, h₂, Nat.cast_add, Nat.cast_one]
  rw [h₁, h₀]
  calc
    _ = l + (m + r) + 2 - ((b.outerArity : ZMod 2) + b.length) := by abel
    _ = _ := by rw [h₃, show (2 : ZMod 2) = 1 + 1 by decide]; abel

end JainFirst.AInfinityCategory.BarPaths
