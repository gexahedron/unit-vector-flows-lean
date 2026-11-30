module

public import JainFirst.StrictifySeidelCoalgebra

/-!
# Infinite compositions of formal bar coordinate changes

The finite composites are in Seidel's order: each new coordinate change is composed on
the left. If the change at stage `n` is the identity on words of length at most `n`,
their Taylor components stabilise. The resulting infinite composite is a coalgebra
equivalence, and conjugation by it agrees with finite-stage conjugation in bounded
length. This is an algebraic limit; no topology or completeness hypothesis is needed.
-/

public noncomputable section

open TauCeti ReducedTensorWords

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Seidel.Bar

universe w v

variable {K : Type w} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]

/-- Taylor components of the composite with `f` applied after `g`. -/
def composeTaylor (f g : Words K M →ₗ[K] M) : Words K M →ₗ[K] M :=
  f ∘ₗ coalgHom K g

/-- Composition of Taylor data expands to composition of the full coalgebra maps. -/
theorem expansion_composeTaylor (f g : Words K M →ₗ[K] M) :
    coalgHom K (composeTaylor f g) = coalgHom K f ∘ₗ coalgHom K g := by
  apply (isCoalgHom_coalgHom _).eq_of_letter_comp_eq
    ((isCoalgHom_coalgHom _).comp (isCoalgHom_coalgHom _))
  rw [letter_comp_coalgHom, ← LinearMap.comp_assoc, letter_comp_coalgHom]
  rfl

/-- Identity unary components are preserved under composition. -/
theorem composeTaylor_identityUnary {f g : Words K M →ₗ[K] M}
    (hf : IdentityUnary f) (hg : IdentityUnary g) : IdentityUnary (composeTaylor f g) := by
  apply LinearMap.ext
  intro a
  change f (coalgHom K g (ofLetter K M a)) = a
  rw [expansion_ofLetter g hg]
  exact LinearMap.congr_fun hf a

/-- Finite composites, with the empty composite at stage zero. -/
def compositeTaylor (f : ℕ → Words K M →ₗ[K] M) : ℕ → Words K M →ₗ[K] M
  | 0 => letter K M
  | n + 1 => composeTaylor (f n) (compositeTaylor f n)

/-- Every finite composite has identity unary component. -/
theorem compositeTaylor_identityUnary (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n)) (n : ℕ) : IdentityUnary (compositeTaylor f n) := by
  induction n with
  | zero =>
      apply LinearMap.ext
      intro a
      exact letter_ofLetter K M a
  | succ n ih => exact composeTaylor_identityUnary (h₁ n) ih

/-- The coalgebra map of a successive finite composite is in the stated composition order. -/
theorem expansion_compositeTaylor_succ (f : ℕ → Words K M →ₗ[K] M) (n : ℕ) :
    coalgHom K (compositeTaylor f (n + 1)) =
      coalgHom K (f n) ∘ₗ coalgHom K (compositeTaylor f n) :=
  expansion_composeTaylor _ _

/-- Changes which start in increasing arities make their finite composites stabilise. -/
theorem compositeTaylor_stable (f : ℕ → Words K M →ₗ[K] M)
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z)
    (n : ℕ) (z : Words K M) (hz : z ∈ filtration K M n) :
    compositeTaylor f (n + 1) z = compositeTaylor f n z := by
  change f n (coalgHom K (compositeTaylor f n) z) = compositeTaylor f n z
  rw [hf n _ ((isCoalgHom_coalgHom _).mem_filtration hz)]
  exact LinearMap.congr_fun (letter_comp_coalgHom _) z

/-- The infinite composite of changes starting in increasing arities. -/
def infiniteComposite (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z) :
    Words K M ≃ₗ[K] Words K M :=
  limitEquiv (compositeTaylor f) (compositeTaylor_stable f hf)
    (compositeTaylor_identityUnary f h₁ 1)

/-- The infinite composite agrees with each sufficiently late finite composite. -/
theorem infiniteComposite_eq_stage (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z)
    {n : ℕ} {z : Words K M} (hz : z ∈ filtration K M n) :
    infiniteComposite f h₁ hf z = coalgHom K (compositeTaylor f n) z :=
  limitEquiv_eq_stage _ _ _ hz

/-- The infinite composite is a coalgebra map. -/
theorem infiniteComposite_isCoalgHom (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z) :
    IsCoalgHom K (infiniteComposite f h₁ hf).toLinearMap :=
  coordinateEquiv_isCoalgHom (limitTaylor (compositeTaylor f))
    (limitTaylor_identityUnary (compositeTaylor f) (compositeTaylor_stable f hf)
      (compositeTaylor_identityUnary f h₁ 1))

/-- The inverse infinite composite is also a coalgebra map. -/
theorem infiniteComposite_symm_isCoalgHom (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z) :
    IsCoalgHom K (infiniteComposite f h₁ hf).symm.toLinearMap :=
  (infiniteComposite_isCoalgHom f h₁ hf).linearEquiv_symm

/-- The infinite composite fixes each single letter exactly. -/
theorem infiniteComposite_ofLetter (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z) (a : M) :
    infiniteComposite f h₁ hf (ofLetter K M a) = ofLetter K M a := by
  rw [infiniteComposite_eq_stage f h₁ hf (ofLetter_mem_filtration K M a)]
  exact expansion_ofLetter _ (compositeTaylor_identityUnary f h₁ 1) a

/-- Two coalgebra equivalences agreeing in bounded length have inverses agreeing there. -/
theorem inverse_eq_of_eq (e e' : Words K M ≃ₗ[K] Words K M)
    (he' : IsCoalgHom K e'.toLinearMap) {n : ℕ}
    (h : ∀ z ∈ filtration K M n, e z = e' z) {z : Words K M}
    (hz : z ∈ filtration K M n) : e.symm z = e'.symm z := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := h _ (he'.linearEquiv_symm.mem_filtration hz)
  simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hh.symm

/-- Conjugations agreeing in bounded coordinates agree on a length-preserving differential. -/
theorem pullback_eq_of_equiv_eq (e e' : Words K M ≃ₗ[K] Words K M)
    (he' : IsCoalgHom K e'.toLinearMap) (D : Module.End K (Words K M)) {n : ℕ}
    (h : ∀ z ∈ filtration K M n, e z = e' z)
    (hD : ∀ z ∈ filtration K M n, D z ∈ filtration K M n)
    {z : Words K M} (hz : z ∈ filtration K M n) : pullback e D z = pullback e' D z := by
  change e.symm (D (e z)) = e'.symm (D (e' z))
  rw [h z hz]
  exact inverse_eq_of_eq e e' he' h (hD _ (he'.mem_filtration hz))

/-- The limit pullback is equal to finite-stage pullback in every stabilised arity. -/
theorem infiniteComposite_pullback_eq_stage (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z)
    (t : Words K M →ₗ[K] M) {n : ℕ} {z : Words K M}
    (hz : z ∈ filtration K M n) :
    pullback (infiniteComposite f h₁ hf) (coderiv K t) z =
      pullback (coordinateEquiv (compositeTaylor f n)
        (compositeTaylor_identityUnary f h₁ n)) (coderiv K t) z :=
  pullback_eq_of_equiv_eq _ _ (coordinateEquiv_isCoalgHom _ _) _
    (fun _ hw ↦ infiniteComposite_eq_stage f h₁ hf hw)
    (fun _ hw ↦ coderiv_mem_filtration K t hw) hz

/-- A square-zero bar coderivation remains a square-zero coderivation after the infinite
composition. The assumptions concern only the actual finite coordinate data and the old
differential; there is no limit-existence premise. -/
theorem infiniteComposite_pullback_laws (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z)
    (t : Words K M →ₗ[K] M) (ht : coderiv K t ∘ₗ coderiv K t = 0) :
    IsCoderivation K (pullback (infiniteComposite f h₁ hf) (coderiv K t)) ∧
      pullback (infiniteComposite f h₁ hf) (coderiv K t) ∘ₗ
        pullback (infiniteComposite f h₁ hf) (coderiv K t) = 0 :=
  ⟨pullback_isCoderivation _ (infiniteComposite_isCoalgHom f h₁ hf) _
      (isCoderivation_coderiv K t), pullback_square_zero _ _ ht⟩

/-- Transport in the forward direction: the new differential is `e D e⁻¹`. This
orientation makes successive transports correspond to composition on the left. -/
@[expose]
def pushforward (e : Words K M ≃ₗ[K] Words K M) (D : Module.End K (Words K M)) :
    Module.End K (Words K M) := pullback e.symm D

/-- Forward transport has the exact intertwining equation with `e`. -/
theorem pushforward_intertwines (e : Words K M ≃ₗ[K] Words K M)
    (D : Module.End K (Words K M)) :
    pushforward e D ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ D := by
  apply LinearMap.ext
  intro z
  simp only [pushforward, pullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

/-- Forward transport is compatible with the stated order of finite compositions. -/
theorem pushforward_trans (e e' : Words K M ≃ₗ[K] Words K M)
    (D : Module.End K (Words K M)) :
    pushforward (e.trans e') D = pushforward e' (pushforward e D) := by
  apply LinearMap.ext
  intro z
  simp only [pushforward, pullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]

/-- The forward transported differential also agrees with finite-stage transport in
each stabilised arity. -/
theorem infiniteComposite_pushforward_eq_stage (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z)
    (t : Words K M →ₗ[K] M) {n : ℕ} {z : Words K M}
    (hz : z ∈ filtration K M n) :
    pushforward (infiniteComposite f h₁ hf) (coderiv K t) z =
      pushforward (coordinateEquiv (compositeTaylor f n)
        (compositeTaylor_identityUnary f h₁ n)) (coderiv K t) z := by
  apply pullback_eq_of_equiv_eq _ _ (coordinateEquiv_symm_isCoalgHom _ _) _ _
    (fun _ hw ↦ coderiv_mem_filtration K t hw) hz
  intro w hw
  apply inverse_eq_of_eq _ _ (coordinateEquiv_isCoalgHom _ _) _ hw
  exact fun _ hv ↦ infiniteComposite_eq_stage f h₁ hf hv

/-- In Seidel's forward convention the infinite transport is again a square-zero
coderivation, with no additional existence premise. -/
theorem infiniteComposite_pushforward_laws (f : ℕ → Words K M →ₗ[K] M)
    (h₁ : ∀ n, IdentityUnary (f n))
    (hf : ∀ n, ∀ z ∈ filtration K M n, f n z = letter K M z)
    (t : Words K M →ₗ[K] M) (ht : coderiv K t ∘ₗ coderiv K t = 0) :
    IsCoderivation K (pushforward (infiniteComposite f h₁ hf) (coderiv K t)) ∧
      pushforward (infiniteComposite f h₁ hf) (coderiv K t) ∘ₗ
        pushforward (infiniteComposite f h₁ hf) (coderiv K t) = 0 :=
  ⟨pullback_isCoderivation _ (infiniteComposite_symm_isCoalgHom f h₁ hf) _
      (isCoderivation_coderiv K t), pullback_square_zero _ _ ht⟩

end JainFirst.AInfinityCategory.Seidel.Bar
