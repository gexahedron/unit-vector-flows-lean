module

public import JainFirst.Pairwise.CanonicalDoubleWeights
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Applying canonical doubled weights to the existing exact-sequence interface

This adapter consumes an actual `ShortComplex (ModuleCat ℤ)` together with
its proved `ShortExact` property and an actual additive equivalence of the
last term with `ZMod 2`. These are precisely the forms of the native trine
homology results. No relative basis is an input.

The adapter is compiled against Mathlib's exact-sequence implementation.
The large native geometric import closure is not imported by this file.
-/

noncomputable section

namespace JainFirst.Pairwise.CanonicalDoubleWeights

open CategoryTheory

variable (C : ShortComplex (ModuleCat ℤ)) (hC : C.ShortExact)
  (e : C.X₃ ≃+ ZMod 2)

include hC e

theorem exactSequence_double_exists (a : C.X₂) :
    ∃ s : C.X₁, C.f s = (2 : ℕ) • a := by
  apply double_lift_exists_of_exact C.f.hom.toAddMonoidHom C.g.hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp hC.exact)
  intro q
  apply e.injective
  rw [map_nsmul, map_zero]
  exact CharTwo.two_nsmul (e q)

/-- The unique doubled lift in the actual short exact sequence. -/
def exactSequenceDoubleLift : C.X₂ →+ C.X₁ :=
  doubleLift C.f.hom.toAddMonoidHom hC.moduleCat_injective_f
    (exactSequence_double_exists C hC e)

theorem exactSequenceDoubleLift_spec (a : C.X₂) :
    C.f (exactSequenceDoubleLift C hC e a) = (2 : ℕ) • a := by
  exact doubleLift_spec C.f.hom.toAddMonoidHom hC.moduleCat_injective_f
    (exactSequence_double_exists C hC e) a

theorem exactSequenceDoubleLift_image (s : C.X₁) :
    exactSequenceDoubleLift C hC e (C.f s) = (2 : ℕ) • s :=
  doubleLift_image _ _ _ s

variable {G : Type*} [AddCommGroup G]

/-- A square-root sphere character gives the relative character directly. -/
def exactSequenceCharacter (root : C.X₁ →+ G) : C.X₂ →+ G :=
  root.comp (exactSequenceDoubleLift C hC e)

theorem exactSequenceCharacter_image (root : C.X₁ →+ G) (s : C.X₁) :
    exactSequenceCharacter C hC e root (C.f s) = (2 : ℕ) • root s := by
  simp [exactSequenceCharacter, exactSequenceDoubleLift_image]

variable {K : Type*} [Field K] [CharP K 2]

/-- Any native character with the same sphere values equals this constructor. -/
theorem exactSequenceCharacter_unique (root : C.X₁ →+ Additive Kˣ)
    (chi : C.X₂ →+ Additive Kˣ) (hchi : ∀ s, chi (C.f s) = (2 : ℕ) • root s) :
    chi = exactSequenceCharacter C hC e root := by
  apply unit_character_ext C.f.hom.toAddMonoidHom (exactSequence_double_exists C hC e)
  apply AddMonoidHom.ext
  intro s
  exact (hchi s).trans (exactSequenceCharacter_image C hC e root s).symm

/-- Antipodal inversion is a consequence of the action on the first term. -/
theorem exactSequenceCharacter_antipodal (root : C.X₁ →+ Additive Kˣ)
    (rho : C.X₂ →+ C.X₂) (hrho : ∀ s, rho (C.f s) = -(C.f s)) (a : C.X₂) :
    exactSequenceCharacter C hC e root (rho a) =
      -(exactSequenceCharacter C hC e root a) :=
  unit_character_negation C.f.hom.toAddMonoidHom (exactSequence_double_exists C hC e)
    (exactSequenceCharacter C hC e root) rho hrho a

end JainFirst.Pairwise.CanonicalDoubleWeights
