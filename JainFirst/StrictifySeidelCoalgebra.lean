module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Filtration.CoalgHom
import all TauCeti.LinearAlgebra.TensorCoalgebra.Coderivation

/-!
# Formal changes of coordinates on the unsigned bar coalgebra

This is the characteristic-independent coalgebra input to Seidel's recursion. A Taylor
map with identity unary component extends to an invertible coalgebra map. Conjugation
preserves the coderivation and square-zero laws. Stabilising Taylor maps have an actual
coalgebra limit, with identity unary component when all the finite stages have one.

No integer grading is imposed on the letters. Thus these constructions apply to the
unsigned bar coalgebras used for parity categories in characteristic two.
-/

public noncomputable section

open scoped TensorProduct
open TauCeti ReducedTensorWords

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Seidel.Bar

universe w v

variable {K : Type w} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]

/-- The reduced tensor coalgebra on the module of letters. -/
abbrev Words (K : Type w) [CommRing K] (M : Type v) [AddCommGroup M] [Module K M] :=
  ReducedTensorWords K M

/-- Taylor data of a formal diffeomorphism whose unary component is the identity. -/
@[expose]
def IdentityUnary (f : Words K M →ₗ[K] M) : Prop :=
  f ∘ₗ ofLetter K M = LinearMap.id

/-- The coalgebra expansion of identity-unary Taylor data fixes each single letter. -/
theorem expansion_ofLetter (f : Words K M →ₗ[K] M) (hf : IdentityUnary f) (a : M) :
    coalgHom K f (ofLetter K M a) = ofLetter K M a := by
  rw [coalgHom_ofLetter]
  exact congrArg (ofLetter K M) (LinearMap.congr_fun hf a)

/-- Identity-unary Taylor data define a bijection of the entire reduced bar coalgebra. -/
theorem expansion_bijective (f : Words K M →ₗ[K] M) (hf : IdentityUnary f) :
    Function.Bijective (coalgHom K f) :=
  (isCoalgHom_coalgHom f).bijective_of_comp_ofLetter_eq
    (LinearMap.ext (expansion_ofLetter f hf))

/-- The actual linear equivalence determined by identity-unary Taylor data. -/
@[expose]
def coordinateEquiv (f : Words K M →ₗ[K] M) (hf : IdentityUnary f) :
    Words K M ≃ₗ[K] Words K M :=
  LinearEquiv.ofBijective (coalgHom K f) (expansion_bijective f hf)

/-- The forward coordinate equivalence is the usual coalgebra expansion. -/
theorem coordinateEquiv_toLinearMap (f : Words K M →ₗ[K] M) (hf : IdentityUnary f) :
    (coordinateEquiv f hf).toLinearMap = coalgHom K f := rfl

/-- The coordinate equivalence is a coalgebra map. -/
theorem coordinateEquiv_isCoalgHom (f : Words K M →ₗ[K] M) (hf : IdentityUnary f) :
    IsCoalgHom K (coordinateEquiv f hf).toLinearMap := isCoalgHom_coalgHom f

/-- The inverse coordinate equivalence is also a coalgebra map. -/
theorem coordinateEquiv_symm_isCoalgHom (f : Words K M →ₗ[K] M)
    (hf : IdentityUnary f) : IsCoalgHom K (coordinateEquiv f hf).symm.toLinearMap :=
  (coordinateEquiv_isCoalgHom f hf).linearEquiv_symm

/-- The inverse coordinate equivalence also fixes every single letter. -/
theorem coordinateEquiv_symm_ofLetter (f : Words K M →ₗ[K] M) (hf : IdentityUnary f)
    (a : M) : (coordinateEquiv f hf).symm (ofLetter K M a) = ofLetter K M a := by
  apply (coordinateEquiv f hf).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (expansion_ofLetter f hf a).symm

/-- Pull back an endomorphism along a change of bar coordinates. -/
@[expose]
def pullback (e : Words K M ≃ₗ[K] Words K M) (D : Module.End K (Words K M)) :
    Module.End K (Words K M) :=
  e.symm.toLinearMap ∘ₗ D ∘ₗ e.toLinearMap

/-- Conjugation gives the exact intertwining equation, before taking Taylor components. -/
theorem pullback_intertwines (e : Words K M ≃ₗ[K] Words K M)
    (D : Module.End K (Words K M)) :
    e.toLinearMap ∘ₗ pullback e D = D ∘ₗ e.toLinearMap := by
  apply LinearMap.ext
  intro z
  simp only [pullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- Pullback preserves a square-zero differential. -/
theorem pullback_square_zero (e : Words K M ≃ₗ[K] Words K M)
    (D : Module.End K (Words K M)) (hD : D ∘ₗ D = 0) :
    pullback e D ∘ₗ pullback e D = 0 := by
  apply LinearMap.ext
  intro z
  have h := LinearMap.congr_fun hD (e z)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp only [pullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, h, map_zero, LinearMap.zero_apply]

/-- Conjugating a coderivation by a coalgebra equivalence gives a coderivation. -/
theorem pullback_isCoderivation (e : Words K M ≃ₗ[K] Words K M)
    (he : IsCoalgHom K e.toLinearMap) (D : Module.End K (Words K M))
    (hD : IsCoderivation K D) : IsCoderivation K (pullback e D) := by
  rw [isCoderivation_iff]
  apply LinearMap.ext
  intro z
  change deconcatenation K M (e.symm.toLinearMap (D (e.toLinearMap z))) = _
  rw [he.linearEquiv_symm.deconcatenation_apply, hD.deconcatenation_apply,
    he.deconcatenation_apply]
  have hmaps :
      TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ∘ₗ
          (LinearMap.rTensor (Words K M) D + LinearMap.lTensor (Words K M) D) ∘ₗ
          TensorProduct.map e.toLinearMap e.toLinearMap =
        LinearMap.rTensor (Words K M) (pullback e D) +
          LinearMap.lTensor (Words K M) (pullback e D) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, pullback]
  exact LinearMap.congr_fun hmaps (deconcatenation K M z)

/-- The conjugated differential is the coderivation of its own Taylor components. -/
theorem coderiv_pullback_taylor (e : Words K M ≃ₗ[K] Words K M)
    (he : IsCoalgHom K e.toLinearMap) (D : Module.End K (Words K M))
    (hD : IsCoderivation K D) :
    coderiv K (letter K M ∘ₗ pullback e D) = pullback e D :=
  (isCoderivation_coderiv K _).eq_of_letter_comp_eq
    (pullback_isCoderivation e he D hD) (letter_comp_coderiv K _)

/-- A coordinate change with no components through order `r` is the identity there. -/
theorem coordinateEquiv_eq_self (φ : Words K M →ₗ[K] M)
    (hφ₁ : φ ∘ₗ ofLetter K M = 0) {r : ℕ}
    (hφ : ∀ z ∈ filtration K M r, φ z = 0) {z : Words K M}
    (hz : z ∈ filtration K M r) :
    coordinateEquiv (letter K M + φ)
      (by ext a; simp only [LinearMap.comp_apply, LinearMap.add_apply,
        letter_ofLetter, show φ (ofLetter K M a) = 0 from LinearMap.congr_fun hφ₁ a,
        add_zero, LinearMap.id_apply]) z = z :=
  coalgHom_letter_add_apply_eq_self_of_mem_filtration hφ hz

/-- A coalgebra equivalence which is the identity in bounded length has the same property
for its inverse. -/
theorem symm_eq_self_of_eq_self (e : Words K M ≃ₗ[K] Words K M) {r : ℕ}
    (he : ∀ z ∈ filtration K M r, e z = z) {z : Words K M}
    (hz : z ∈ filtration K M r) : e.symm z = z := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he z hz]

/-- Pullback agrees with the old differential in every order where coordinates are fixed. -/
theorem pullback_eq_of_eq_self (e : Words K M ≃ₗ[K] Words K M)
    (D : Module.End K (Words K M)) {r : ℕ}
    (he : ∀ z ∈ filtration K M r, e z = z)
    (hD : ∀ z ∈ filtration K M r, D z ∈ filtration K M r)
    {z : Words K M} (hz : z ∈ filtration K M r) : pullback e D z = D z := by
  change e.symm (D (e z)) = D z
  rw [he z hz, symm_eq_self_of_eq_self e he (hD z hz)]

/-- Taylor data obtained by taking the arity-`k` component from the `k`-th finite stage. -/
def limitTaylor (f : ℕ → Words K M →ₗ[K] M) : Words K M →ₗ[K] M :=
  DirectSum.toModule K _ _ fun k ↦ f k.1 ∘ₗ of K M k

section Limit

variable (f : ℕ → Words K M →ₗ[K] M)
  (hf : ∀ n, ∀ z ∈ filtration K M n, f (n + 1) z = f n z)

include hf

/-- Stabilisation at successive stages implies stabilisation at all later stages. -/
theorem stage_eq_of_le {k n : ℕ} (hkn : k ≤ n) {z : Words K M}
    (hz : z ∈ filtration K M k) : f n z = f k z := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih => rw [hf n z (filtration_monotone K M hkn hz), ih]

/-- The arity-wise limit equals each sufficiently late finite stage in bounded length. -/
theorem limitTaylor_eq_stage {n : ℕ} {z : Words K M} (hz : z ∈ filtration K M n) :
    limitTaylor f z = f n z := by
  have h : filtration K M n ≤ LinearMap.eqLocus (limitTaylor f) (f n) := by
    rw [filtration_le_iff]
    rintro k hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_eqLocus, limitTaylor, toModule_of, LinearMap.comp_apply,
      stage_eq_of_le f hf hk (of_mem_filtration K M le_rfl x)]
  exact h hz

/-- The entire coalgebra expansion of the limit stabilises arity-wise, not only its letters. -/
theorem expansion_limit_eq_stage {n : ℕ} {z : Words K M}
    (hz : z ∈ filtration K M n) : coalgHom K (limitTaylor f) z = coalgHom K (f n) z :=
  (isCoalgHom_coalgHom _).apply_eq_of_mem_filtration (isCoalgHom_coalgHom _)
    (fun w hw ↦ by
      change (letter K M ∘ₗ coalgHom K (limitTaylor f)) w =
        (letter K M ∘ₗ coalgHom K (f n)) w
      rw [letter_comp_coalgHom, letter_comp_coalgHom, limitTaylor_eq_stage f hf hw]) hz

/-- Identity unary components pass to the arity-wise limit. -/
theorem limitTaylor_identityUnary (h₁ : IdentityUnary (f 1)) :
    IdentityUnary (limitTaylor f) := by
  apply LinearMap.ext
  intro a
  change limitTaylor f (ofLetter K M a) = a
  rw [limitTaylor_eq_stage f hf (ofLetter_mem_filtration K M a)]
  exact LinearMap.congr_fun h₁ a

/-- The stabilised formal diffeomorphism is an actual equivalence of bar coalgebras. -/
@[expose]
def limitEquiv (h₁ : IdentityUnary (f 1)) : Words K M ≃ₗ[K] Words K M :=
  coordinateEquiv (limitTaylor f) (limitTaylor_identityUnary f hf h₁)

/-- The infinite coordinate change agrees with the finite one on every bounded arity. -/
theorem limitEquiv_eq_stage (h₁ : IdentityUnary (f 1)) {n : ℕ} {z : Words K M}
    (hz : z ∈ filtration K M n) : limitEquiv f hf h₁ z = coalgHom K (f n) z :=
  expansion_limit_eq_stage f hf hz

end Limit

end JainFirst.AInfinityCategory.Seidel.Bar
