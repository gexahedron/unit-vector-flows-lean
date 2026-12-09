module

public import JainFirst.TrineFloerWeights

/-!
# Uniqueness of the trine lift in characteristic two

In characteristic two a unit whose square is one equals one, so every homomorphism from
`ℤ/2` to `Kˣ` is trivial. On the trine, with `π₁ = H₁ = ℤ/2`, this is the vanishing of the
ambiguity group `H¹(L_△; Kˣ) = Hom(ℤ/2, Kˣ)` of the relative lifts. The existing injectivity
of the restriction from relative to absolute cohomology is packaged here with existence: the
relative lift of a compatible ambient background exists and is unique, and so are its disc
weights.
-/

public section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst

section Units

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic two the only square root of one is one. -/
theorem units_eq_one_of_sq_eq_one {x : Kˣ} (h : x ^ 2 = 1) : x = 1 := by
  apply Units.ext
  apply CharTwo.sq_injective
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow] using
    congrArg (fun z : Kˣ ↦ (z : K)) h

/-- Every additive homomorphism from `ℤ/2` to the multiplicative group is trivial in
characteristic two. -/
theorem zmodTwo_hom_units_eq_zero (f : ZMod 2 →+ Additive Kˣ) : f = 0 := by
  have h1 : f 1 = 0 := by
    have h : (2 : ℕ) • f 1 = 0 := by
      rw [← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero]
    change (f 1).toMul = 1
    exact units_eq_one_of_sq_eq_one (by simpa using congrArg Additive.toMul h)
  apply AddMonoidHom.ext
  intro x
  fin_cases x
  · exact map_zero f
  · exact h1

/-- `Hom(ℤ/2, Kˣ)` has exactly one element in characteristic two. -/
instance : Subsingleton (ZMod 2 →+ Additive Kˣ) :=
  ⟨fun f g ↦ (zmodTwo_hom_units_eq_zero f).trans (zmodTwo_hom_units_eq_zero g).symm⟩

/-- Multiplicative form: every homomorphism `Multiplicative (ZMod 2) →* Kˣ` is trivial. -/
theorem zmodTwo_monoidHom_units_eq_one (f : Multiplicative (ZMod 2) →* Kˣ) : f = 1 := by
  have h := zmodTwo_hom_units_eq_zero (MonoidHom.toAdditive f)
  refine MonoidHom.ext fun x ↦ ?_
  have hx := congrArg (fun g : ZMod 2 →+ Additive Kˣ ↦ g (Multiplicative.toAdd x)) h
  exact congrArg Additive.toMul hx

end Units

section Trine

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

local notation "Uₘ" K => ModuleCat.of ℤ (Additive Kˣ)

/-- Two lifts of the same ambient trine background coincide in characteristic two. -/
theorem trineBackgroundBrane_subsingleton (q : Fin 3 → Kˣ) :
    Subsingleton (BackgroundBrane trinePair (Uₘ K) (trineSphereBackground q)) :=
  ⟨fun β γ ↦ Subtype.ext
    (injective_trineRelativeBackground_to_absolute (β.property.trans γ.property.symm))⟩

/-- Existence and uniqueness of the trine lift for weights with zero reciprocal sum. -/
theorem existsUnique_trineBackgroundBrane (q : Fin 3 → Kˣ)
    (hq : ∑ i, ((q i : K)⁻¹) = 0) :
    ∃! _β : BackgroundBrane trinePair (Uₘ K) (trineSphereBackground q), True := by
  obtain ⟨_, _, β, _, _⟩ := exists_trineBackgroundBrane q hq
  exact ⟨β, trivial, fun γ _ ↦ (trineBackgroundBrane_subsingleton q).elim γ β⟩

/-- The lift is unique and carries a unique triple of disc weights, which sum to zero. -/
theorem existsUnique_trineDiscWeights (q : Fin 3 → Kˣ)
    (hq : ∑ i, ((q i : K)⁻¹) = 0) :
    ∃! b : Fin 3 → Kˣ, (∑ i, (b i : K)) = 0 ∧
      ∃ β : BackgroundBrane trinePair (Uₘ K) (trineSphereBackground q),
        ∀ i, β.evaluate (trineDiagonalBasis i) = Additive.ofMul (b i) := by
  obtain ⟨b, hb, β, _, hβ⟩ := exists_trineBackgroundBrane q hq
  refine ⟨b, ⟨hb, β, hβ⟩, ?_⟩
  rintro b' ⟨_, β', hβ'⟩
  have h : β' = β := (trineBackgroundBrane_subsingleton q).elim β' β
  subst h
  funext i
  have := (hβ' i).symm.trans (hβ i)
  exact Additive.ofMul.injective this

end Trine

end JainFirst
