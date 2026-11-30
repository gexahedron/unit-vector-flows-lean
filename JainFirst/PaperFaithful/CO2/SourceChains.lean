module

public import JainFirst.PaperFaithful.CO.OpenClosed
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import all JainFirst.PaperFaithful.CO.OpenClosed
import all Mathlib.LinearAlgebra.Finsupp.VectorSpace
import all Mathlib.LinearAlgebra.DFinsupp
import all Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-!
# Based chord words and the Hochschild tensor source

The finite-support presentation of the counted open--closed source is exactly the
direct sum of tensor powers with one distinguished input. It is not a quotient by
cyclic rotations. The equivalence below sends each chord word to its literal tensor
of basis chords. It includes words of length one, corresponding to Hochschild length
zero. Square-zero of the cyclic contraction operator is a separate algebraic claim.
-/

public noncomputable section

open scoped DirectSum TensorProduct

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable (k Γ : Type*) [CommRing k]

/-- Hochschild words with a distinguished first input. -/
abbrev BasedWord := Σ n : ℕ, Fin (n + 1) → Γ

/-- The ordinary direct-sum tensor source, before taking its cyclic differential. -/
abbrev TensorChains := ⨁ n : ℕ, ⨂[k] (_ : Fin (n + 1)), (Γ →₀ k)

/-- The tensor of basis chords belonging to one based word. -/
def basisTensor (v : BasedWord Γ) : TensorChains k Γ :=
  DirectSum.lof k ℕ _ v.1 (PiTensorProduct.tprod k (fun j ↦ Finsupp.single (v.2 j) 1))

/-- Expanding tensors in the chord basis gives the finite-support based-word module. -/
def tensorWordEquiv : TensorChains k Γ ≃ₗ[k] (BasedWord Γ →₀ k) := by
  classical
  exact (DFinsupp.mapRange.linearEquiv fun n : ℕ ↦
    (PiTensorProduct.ofFinsuppEquiv' :
      (⨂[k] (_ : Fin (n + 1)), (Γ →₀ k)) ≃ₗ[k] ((Fin (n + 1) → Γ) →₀ k))) ≪≫ₗ
        (sigmaFinsuppLequivDFinsupp k).symm

/-- Literal tensors of basis chords expand to precisely their own based word. -/
@[simp] theorem tensorWordEquiv_basisTensor (v : BasedWord Γ) :
    tensorWordEquiv k Γ (basisTensor k Γ v) = Finsupp.single v 1 := by
  classical
  rcases v with ⟨n, v⟩
  apply (sigmaFinsuppLequivDFinsupp k).injective
  simp only [tensorWordEquiv, basisTensor, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change DFinsupp.mapRange
    (fun m (x : ⨂[k] (_ : Fin (m + 1)), (Γ →₀ k)) ↦
      (PiTensorProduct.ofFinsuppEquiv' : _ ≃ₗ[k] ((Fin (m + 1) → Γ) →₀ k)) x)
    (fun _ ↦ map_zero _)
    (DFinsupp.single n ((PiTensorProduct.tprod k) fun j ↦ Finsupp.single (v j) (1 : k))) = _
  rw [DFinsupp.mapRange_single, PiTensorProduct.ofFinsuppEquiv'_tprod_single]
  simp

/-- The inverse source identification sends a chord word to its tensor, with no
completion, cyclic quotient, or choice of a geometric map. -/
@[simp] theorem tensorWordEquiv_symm_single (v : BasedWord Γ) :
    (tensorWordEquiv k Γ).symm (Finsupp.single v 1) = basisTensor k Γ v :=
  (LinearEquiv.symm_apply_eq _).mpr (tensorWordEquiv_basisTensor k Γ v).symm

/-- Evaluation on the basis tensors determines every linear map out of this source. -/
theorem tensorChains_ext {N : Type*} [AddCommGroup N] [Module k N]
    {f g : TensorChains k Γ →ₗ[k] N}
    (h : ∀ v, f (basisTensor k Γ v) = g (basisTensor k Γ v)) : f = g := by
  have he : f ∘ₗ (tensorWordEquiv k Γ).symm.toLinearMap =
      g ∘ₗ (tensorWordEquiv k Γ).symm.toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    intro v
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne,
      tensorWordEquiv_symm_single] using h v
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (tensorWordEquiv k Γ).symm.surjective x
  exact LinearMap.congr_fun he v

end JainFirst.PaperFaithful.CO2
