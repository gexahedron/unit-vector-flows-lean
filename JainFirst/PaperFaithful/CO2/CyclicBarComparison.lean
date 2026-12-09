module

public import JainFirst.PaperFaithful.CO2.CyclicBoundary
import all JainFirst.PaperFaithful.CO2.CyclicBoundary
import all JainFirst.PaperFaithful.CO2.CyclicEmbedding
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityBarPaths

/-!
# Local path coordinates for the cyclic-to-bar comparison

The cut permutation transports each cyclic collapse to an ordinary path block.
The marked path survives that collapse, and the exterior tensor is linear in its
new output. These identities use the literal basis, with no cyclic quotient.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open TauCeti ReducedTensorWords
open JainFirst.AInfinityCategory

namespace JainFirst.PaperFaithful.CO2.CyclicEmbedding

set_option backward.isDefEq.respectTransparency false

/-- The positive linear block specified by its arity minus one and starting position. -/
@[expose] def linearBlock {n : ℕ} (r : Fin (n + 1)) (p : Fin (n - r.val + 1)) :
    AInfinityBlock (n + 1) :=
  ⟨r.succ, ⟨p.val, by have := p.isLt; simp only [Fin.val_succ]; omega⟩⟩

/-- The two formulas for the surviving length agree. -/
theorem linearBlock_outerArity {n : ℕ} (r : Fin (n + 1))
    (p : Fin (n - r.val + 1)) : (linearBlock r p).outerArity = n - r.val + 1 := by
  have hp := p.isLt
  have hr := r.isLt
  dsimp [linearBlock, AInfinityBlock.outerArity, AInfinityBlock.tail,
    AInfinityBlock.start, AInfinityBlock.length]
  omega

/-- The same cut permutation in the length convention of based words. -/
@[expose] def cut {n : ℕ} (r : Fin (n + 1)) (j : Fin (n + 1))
    (p : Fin (n - r.val + 1)) : Fin (n + 1) × Fin (n - r.val + 1) := by
  have he : (n + 1) - r.val = n - r.val + 1 := by have := r.isLt; omega
  let c := CyclicCuts.forward (n + 1) r.val r.isLt (j, Fin.cast he.symm p)
  exact (c.1, Fin.cast he c.2)

private theorem cut_mark {n : ℕ} (r : Fin (n + 1)) (j : Fin (n + 1))
    (p : Fin (n - r.val + 1)) :
    (cut r j p).2.val =
      if j.val < p.val then j.val else if p.val + r.val < j.val then j.val - r.val
      else p.val := by
  simp only [cut, Fin.val_cast]
  exact CyclicCuts.forward_mark _ _ _ _ _

private def cutEquiv {n : ℕ} (r : Fin (n + 1)) :
    Fin (n + 1) × Fin (n - r.val + 1) ≃ Fin (n + 1) × Fin (n - r.val + 1) := by
  have he : (n + 1) - r.val = n - r.val + 1 := by have := r.isLt; omega
  let e := Equiv.prodCongr (Equiv.refl (Fin (n + 1))) (finCongr he.symm)
  exact e.trans ((CyclicCuts.equiv (n + 1) r.val r.isLt).trans e.symm)

private theorem cutEquiv_apply {n : ℕ} (r : Fin (n + 1))
    (x : Fin (n + 1) × Fin (n - r.val + 1)) :
    cutEquiv r x = cut r x.1 x.2 := by
  simp [cutEquiv, cut, CyclicCuts.equiv_apply, Prod.map, finCongr]

/-- Interchange cut/block indices with cyclic-block/output-cut indices. -/
theorem sum_cut {A : Type*} [AddCommMonoid A] {n : ℕ} (r : Fin (n + 1))
    (f : Fin (n + 1) → Fin (n - r.val + 1) → A) :
    (∑ j, ∑ p, f (cut r j p).1 (cut r j p).2) = ∑ a, ∑ t, f a t := by
  simpa only [Fintype.sum_prod_type, cutEquiv_apply] using
    (cutEquiv r).sum_comp (fun x ↦ f x.1 x.2)

/-- Linear replacement in the counted convention for the surviving length. -/
@[expose] def replace {M : Type*} {n : ℕ} (r : Fin (n + 1))
    (p : Fin (n - r.val + 1)) (x : Fin (n + 1) → M) (y : M) :
    Fin (n - r.val + 1) → M := fun i ↦
  if i.val < p.val then x ⟨i.val, by have := i.isLt; have := r.isLt; omega⟩
  else if i.val = p.val then y else
    x ⟨i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩

private theorem outerPath_coordinate {n : ℕ} (r : Fin (n + 1)) (j : Fin (n + 1))
    (p : Fin (n - r.val + 1)) (i : Fin ((linearBlock r p).outerArity + 1)) :
    (linearBlock r p).outerPath (path j) i = path (cut r j p).2
      (Fin.cast (congrArg (· + 1) (linearBlock_outerArity r p)) i) := by
  have hr := r.isLt
  have hp := p.isLt
  have hj := j.isLt
  have hi := i.isLt
  have he := linearBlock_outerArity r p
  simp only [AInfinityBlock.outerPath, path, Fin.val_cast, linearBlock, AInfinityBlock.start,
    AInfinityBlock.length, Fin.val_succ]
  rw [cut_mark]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem replaceInputs_coordinate {M : Type*} {n : ℕ} (r : Fin (n + 1))
    (p : Fin (n - r.val + 1)) (x : Fin (n + 1) → M) (y : M)
    (i : Fin (linearBlock r p).outerArity) :
    (linearBlock r p).replaceInputs x y i =
      replace r p x y (Fin.cast (linearBlock_outerArity r p) i) := by
  simp only [AInfinityBlock.replaceInputs, replace, linearBlock, Fin.val_cast,
    AInfinityBlock.start, AInfinityBlock.length, Fin.val_succ]
  split_ifs <;> rfl

variable {k Γ O : Type*} [CommRing k] {Q : ParityLinearQuiver k O}
  (T : O) (b : Module.Basis Γ k (Q.hom T T))

private def wordMultilinear {N : ℕ} (hN : 0 < N) (j : Fin N) :
    MultilinearMap (RingHom.id k) (fun _ : Fin N ↦ Q.hom T T)
      (ReducedTensorWords k (BarPaths.Edges (Q := Q) (label T))) :=
  (ReducedTensorWords.of k _ ⟨N, hN⟩).compMultilinearMap
    ((PiTensorProduct.tprod k).compLinearMap
      (fun i ↦ BarPaths.edgeIn (label T) (BarPaths.edge (path j) i)))

private theorem wordMultilinear_apply {N : ℕ} (hN : 0 < N) (j : Fin N)
    (x : Fin N → Q.hom T T) :
    wordMultilinear T hN j x = BarPaths.word (label T) hN (path j) x := by rfl

private def replaceWordLinear {n : ℕ} (r : Fin (n + 1))
    (j p : Fin (n - r.val + 1)) (x : Fin (n + 1) → Q.hom T T) : Q.hom T T →ₗ[k]
      ReducedTensorWords k (BarPaths.Edges (Q := Q) (label T)) :=
  (wordMultilinear T (by omega) j).toLinearMap (replace r p x 0) p

private theorem replaceWordLinear_apply {n : ℕ} (r : Fin (n + 1))
    (j p : Fin (n - r.val + 1)) (x : Fin (n + 1) → Q.hom T T) (y : Q.hom T T) :
    replaceWordLinear T r j p x y =
      BarPaths.word (label T) (by omega) (path j) (replace r p x y) := by
  rw [replaceWordLinear, MultilinearMap.toLinearMap_apply, wordMultilinear_apply]
  apply congrArg (BarPaths.word (label T) (by omega) (path j))
  funext i
  by_cases hi : i = p
  · subst i
    simp [replace]
  · simp [Function.update_of_ne hi, replace,
      show i.val ≠ p.val from fun h ↦ hi (Fin.ext h)]

/-- Expand an inserted output in the actual finite chord basis. -/
theorem replaceWord_basis_sum [Fintype Γ] {n : ℕ} (r : Fin (n + 1))
    (j p : Fin (n - r.val + 1)) (x : Fin (n + 1) → Q.hom T T) (y : Q.hom T T) :
    BarPaths.word (label T) (by omega) (path j) (replace r p x y) =
      ∑ z : Γ, b.repr y z • BarPaths.word (label T) (by omega) (path j)
        (replace r p x (b z)) := by
  simp only [← replaceWordLinear_apply, ← map_smul, ← map_sum]
  rw [b.sum_repr]

private theorem word_outer_replace {n : ℕ} (r : Fin (n + 1)) (j : Fin (n + 1))
    (p : Fin (n - r.val + 1)) (x : Fin (n + 1) → Q.hom T T) (y : Q.hom T T) :
    BarPaths.word (label T) (by have := linearBlock_outerArity r p; omega)
      ((linearBlock r p).outerPath (path j))
      ((linearBlock r p).replaceTuple (H := fun _ _ : Fin 2 ↦ Q.hom T T) (path j) x y) =
        BarPaths.word (label T) (by omega) (path (cut r j p).2) (replace r p x y) := by
  let B := linearBlock r p
  have ht : B.replaceTuple (H := fun _ _ : Fin 2 ↦ Q.hom T T) (path j) x y =
      B.replaceInputs x y := by
    simpa only using B.map_replaceTuple (path j)
      (H := fun _ _ : Fin 2 ↦ Q.hom T T) (fun _ _ a ↦ a) x y
  rw [ht]
  unfold BarPaths.word
  refine ReducedTensorWords.of_tprod_congr k _ _ (linearBlock_outerArity r p) fun i ↦ ?_
  change BarPaths.edgeIn (label T) (BarPaths.edge (B.outerPath (path j)) i)
    (B.replaceInputs x y i) =
      BarPaths.edgeIn (label T) (BarPaths.edge (path (cut r j p).2)
        (Fin.cast (linearBlock_outerArity r p) i))
        (replace r p x y (Fin.cast (linearBlock_outerArity r p) i))
  rw [replaceInputs_coordinate]
  have hed : BarPaths.edge (B.outerPath (path j)) i =
      BarPaths.edge (path (cut r j p).2) (Fin.cast (linearBlock_outerArity r p) i) := by
    apply Prod.ext
    · have hc : Fin.cast (congrArg (· + 1) (linearBlock_outerArity r p)) i.castSucc =
          (Fin.cast (linearBlock_outerArity r p) i).castSucc := Fin.ext rfl
      have h := outerPath_coordinate r j p i.castSucc
      rw [hc] at h
      exact h
    · have hc : Fin.cast (congrArg (· + 1) (linearBlock_outerArity r p)) i.succ =
          (Fin.cast (linearBlock_outerArity r p) i).succ := Fin.ext rfl
      have h := outerPath_coordinate r j p i.succ
      rw [hc] at h
      exact h
  rw [hed]

/-- At the transported cut, the exterior tensor is the collapsed based word. -/
theorem replaceWord_collapse (v : BasedWord Γ) (r : Fin (v.1 + 1))
    (j : Fin (v.1 + 1)) (p : Fin (v.1 - r.val + 1)) (y : Γ) :
    BarPaths.word (label T) (by omega) (path (cut r j p).2)
      (replace r p (fun i ↦ b (rotate v j i)) (b y)) =
        word T b (collapse v r (cut r j p).1 y) (cut r j p).2 := by
  have hc : rotate (collapse v r (cut r j p).1 y) (cut r j p).2 =
      fun i ↦ if i.val < p.val then
        rotate v j ⟨i.val, by have := i.isLt; have := r.isLt; omega⟩
      else if i = p then y else
        rotate v j ⟨i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩ := by
    simpa only [cut] using rotate_collapse v r j p y
  unfold word
  apply congrArg (BarPaths.word (label T) (by omega) (path (cut r j p).2))
  funext i
  rw [hc]
  by_cases h₁ : i.val < p.val
  · simp [replace, h₁]
  · by_cases h₂ : i = p
    · subst i
      simp [replace]
    · simp [replace, h₁, h₂, show i.val ≠ p.val from fun h ↦ h₂ (Fin.ext h)]

variable [CharP k 2] [Fintype Γ] (C : AInfinityCategory Q)

/-- The path differential expanded at every linear cut in the chord basis. -/
theorem differential_word_expansion (v : BasedWord Γ) (j : Fin (v.1 + 1)) :
    BarPaths.differential C (label T) (word T b v j) =
      ∑ r : Fin (v.1 + 1), ∑ p : Fin (v.1 - r.val + 1), ∑ z : Γ,
        b.repr (HochschildBar.endOperations C.m T (r.val + 1)
          (fun i ↦ b (block v r (cut r j p).1 i))) z •
            word T b (collapse v r (cut r j p).1 z) (cut r j p).2 := by
  classical
  rw [word, BarPaths.differential_word, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  let ep : Fin (v.1 + 1 - r.succ.val + 1) ≃ Fin (v.1 - r.val + 1) :=
    finCongr (by simp only [Fin.val_succ]; omega)
  apply Fintype.sum_equiv ep
  intro p
  let q := ep p
  let B := linearBlock r q
  let x : Fin (v.1 + 1) → Q.hom T T := fun i ↦ b (rotate v j i)
  let y : Q.hom T T := C.m B.length (label T ∘ B.innerPath (path j))
    (B.innerTuple (H := fun _ _ : Fin 2 ↦ Q.hom T T) (path j) x)
  have hi : B.innerTuple (H := fun _ _ : Fin 2 ↦ Q.hom T T) (path j) x = B.innerInputs x := by
    simpa only using B.map_innerTuple (path j)
      (H := fun _ _ : Fin 2 ↦ Q.hom T T) (fun _ _ a ↦ a) x
  have hb : block v r (cut r j q).1 = fun i : Fin (r.val + 1) ↦
      rotate v j ⟨q.val + i.val, by have := q.isLt; have := i.isLt; omega⟩ := by
    simpa only [cut] using block_rotate v r j q
  have hy : y = HochschildBar.endOperations C.m T (r.val + 1)
      (fun i ↦ b (block v r (cut r j q).1 i)) := by
    dsimp only [y]
    rw [hi, hb]
    rfl
  change BarPaths.word (label T) _ (B.outerPath (path j))
    (B.replaceTuple (H := fun _ _ : Fin 2 ↦ Q.hom T T) (path j) x y) = _
  rw [word_outer_replace, replaceWord_basis_sum T b]
  apply Finset.sum_congr rfl
  intro z _
  rw [hy]
  congr 1
  exact replaceWord_collapse T b v r j q z

/-- The marked norm intertwines the actual cyclic boundary and the path-bar
differential on each literal based word. -/
theorem differential_embed_single (v : BasedWord Γ) :
    BarPaths.differential C (label T) (embed T b (Finsupp.single v 1)) =
      embed T b (boundary C T b (Finsupp.single v 1)) := by
  classical
  simp only [embed, boundary, Finsupp.linearCombination_single, one_smul,
    map_sum, map_smul, differential_word_expansion, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = ∑ a : Fin (v.1 + 1), ∑ t : Fin (v.1 - r.val + 1), ∑ z : Γ,
        b.repr (HochschildBar.endOperations C.m T (r.val + 1)
          (fun i ↦ b (block v r a i))) z • word T b (collapse v r a z) t :=
      sum_cut r _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

/-- The marked-word embedding reduces cyclic square-zero to its literal basis
comparison with the already proved path-bar differential. -/
theorem boundary_square_of_bar_comparison
    (hcomparison : ∀ v : BasedWord Γ,
      BarPaths.differential C (label T) (embed T b (Finsupp.single v 1)) =
        embed T b (boundary C T b (Finsupp.single v 1))) :
    boundary C T b ∘ₗ boundary C T b = 0 := by
  have hc : BarPaths.differential C (label T) ∘ₗ embed T b =
      embed T b ∘ₗ boundary C T b := by
    apply Finsupp.basisSingleOne.ext
    exact hcomparison
  apply LinearMap.ext
  intro v
  apply embed_injective T b
  change embed T b (boundary C T b (boundary C T b v)) = embed T b 0
  rw [map_zero]
  calc
    _ = BarPaths.differential C (label T) (embed T b (boundary C T b v)) :=
      (LinearMap.congr_fun hc (boundary C T b v)).symm
    _ = BarPaths.differential C (label T)
        (BarPaths.differential C (label T) (embed T b v)) :=
      congrArg (BarPaths.differential C (label T)) (LinearMap.congr_fun hc v).symm
    _ = 0 := differential_square_embed T b C v

/-- The full unsigned cyclic boundary squares to zero, in every finite homogeneous
or nonhomogeneous basis, with no restriction on word length. -/
theorem boundary_square : boundary C T b ∘ₗ boundary C T b = 0 :=
  boundary_square_of_bar_comparison T b C (differential_embed_single T b C)

end JainFirst.PaperFaithful.CO2.CyclicEmbedding
