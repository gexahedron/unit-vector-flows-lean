module

public import JainFirst.PaperFaithful.CO2.SourceChains
public import JainFirst.ParityBarPaths
import all JainFirst.PaperFaithful.CO2.SourceChains
import all JainFirst.ParityBarPaths
import all JainFirst.CurvedAInfinity
import all Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# A characteristic-independent marked-word embedding

Sum over all cuts of a based word, tagging its distinguished letter by the unique
edge from label zero to label one. The coefficient at the cut immediately before
that letter is a left inverse. This avoids division by word length, which would be
invalid in characteristic two. The path-bar square vanishes on the image.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open TauCeti ReducedTensorWords
open JainFirst.AInfinityCategory

namespace JainFirst.PaperFaithful.CO2.CyclicEmbedding

set_option backward.isDefEq.respectTransparency false

variable {k Γ O : Type*} [CommRing k] {Q : ParityLinearQuiver k O}
  (T : O) (b : Module.Basis Γ k (Q.hom T T))

/-- Two copies of the same object keep the distinguished letter visible. -/
abbrev label : Fin 2 → O := fun _ ↦ T

/-- The path changes its tag at exactly the distinguished letter. -/
def path {N : ℕ} (j : Fin N) (i : Fin (N + 1)) : Fin 2 :=
  if i.val ≤ j.val then 0 else 1

/-- Rotate the based word so that its distinguished letter has position `j`. -/
def rotate (v : BasedWord Γ) (j : Fin (v.1 + 1)) : Fin (v.1 + 1) → Γ :=
  fun i ↦ v.2 ⟨(i.val + (v.1 + 1) - j.val) % (v.1 + 1), Nat.mod_lt _ (by omega)⟩

/-- The tagged tensor at one cut of a based word. -/
def word (v : BasedWord Γ) (j : Fin (v.1 + 1)) :
    ReducedTensorWords k (BarPaths.Edges (Q := Q) (label T)) :=
  BarPaths.word (label T) (by omega) (path j) (fun i ↦ b (rotate v j i))

/-- The sum over every cut, retaining the distinguished letter by its edge tag. -/
def embed : (BasedWord Γ →₀ k) →ₗ[k]
    ReducedTensorWords k (BarPaths.Edges (Q := Q) (label T)) :=
  Finsupp.linearCombination k fun v ↦ ∑ j, word T b v j

private def projectLength (n : {n : ℕ // 0 < n}) :
    TensorPower k n.val (BarPaths.Edges (Q := Q) (label T)) →ₗ[k] TensorChains k Γ :=
  match n with
  | ⟨0, h⟩ => (Nat.not_lt_zero 0 h).elim
  | ⟨n + 1, _⟩ => DirectSum.lof k ℕ _ n ∘ₗ PiTensorProduct.map
      (fun i ↦ b.repr.toLinearMap ∘ₗ
        LinearMap.proj (BarPaths.edge (path (0 : Fin (n + 1))) i))

private def project :
    ReducedTensorWords k (BarPaths.Edges (Q := Q) (label T)) →ₗ[k] TensorChains k Γ :=
  DirectSum.toModule k _ _ (projectLength T b)

private theorem rotate_zero (v : BasedWord Γ) : rotate v 0 = v.2 := by
  funext i
  unfold rotate
  apply congrArg v.2
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem project_word (v : BasedWord Γ) (j : Fin (v.1 + 1)) :
    project T b (word T b v j) = if j = 0 then basisTensor k Γ v else 0 := by
  classical
  rcases v with ⟨n, v⟩
  simp only [project, word, BarPaths.word, ReducedTensorWords.of_def,
    DirectSum.toModule_lof, projectLength, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  by_cases hj : j = 0
  · subst j
    simp [basisTensor, BarPaths.letters, BarPaths.edgeIn, LinearMap.proj_apply,
      rotate_zero, Module.Basis.repr_self]
  · rw [ite_eq_right hj]
    have hzero :
        (PiTensorProduct.tprod k fun i : Fin (n + 1) ↦
          (b.repr.toLinearMap ∘ₗ
            LinearMap.proj (BarPaths.edge (path (0 : Fin (n + 1))) i))
              (BarPaths.letters (label T) (path j) (fun i ↦ b (rotate ⟨n, v⟩ j i)) i)) =
        0 := by
      apply (PiTensorProduct.tprod k).map_coord_zero 0
      simp [BarPaths.letters, BarPaths.edgeIn, BarPaths.edge, path,
        hj]
    simp only [LinearMap.comp_apply] at hzero
    rw [hzero, map_zero]

private theorem project_embed :
    (tensorWordEquiv k Γ).toLinearMap ∘ₗ project T b ∘ₗ embed T b = LinearMap.id := by
  classical
  apply Finsupp.basisSingleOne.ext
  intro v
  change tensorWordEquiv k Γ (project T b (embed T b (Finsupp.single v 1))) = _
  simp [embed, Finsupp.linearCombination_single, project_word]

/-- The marked-word norm is injective in every characteristic. -/
theorem embed_injective : Function.Injective (embed T b) := by
  intro x y h
  have he := congrArg (fun z ↦ tensorWordEquiv k Γ (project T b z)) h
  change ((tensorWordEquiv k Γ).toLinearMap ∘ₗ project T b ∘ₗ embed T b) x =
    ((tensorWordEquiv k Γ).toLinearMap ∘ₗ project T b ∘ₗ embed T b) y at he
  simpa only [project_embed, LinearMap.id_apply] using he

variable [CharP k 2] (C : AInfinityCategory Q)

/-- Stasheff makes the path-bar square vanish on every marked-word norm. -/
theorem differential_square_embed (x : BasedWord Γ →₀ k) :
    BarPaths.differential C (label T)
      (BarPaths.differential C (label T) (embed T b x)) = 0 := by
  have h : BarPaths.differential C (label T) ∘ₗ
      BarPaths.differential C (label T) ∘ₗ embed T b = 0 := by
    classical
    apply Finsupp.basisSingleOne.ext
    intro v
    change BarPaths.differential C (label T)
      (BarPaths.differential C (label T) (embed T b (Finsupp.single v 1))) = 0
    simp only [embed, Finsupp.linearCombination_single, one_smul, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    exact BarPaths.differential_square_word C (label T) (by omega) (path j) _
  exact LinearMap.congr_fun h x

end JainFirst.PaperFaithful.CO2.CyclicEmbedding
