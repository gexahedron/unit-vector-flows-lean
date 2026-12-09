module

public import JainFirst.GraphBranes
public import JainFirst.TrineSignedIntersection
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo

/-!
# The trine boundary pairing and weighted Maslov-two coefficients

Reduction of integral singular homology sends the three disc boundaries to the same nonzero
mod-two class. The Kronecker pairing with the degree-one generator is therefore one.
The one- and two-marked evaluation counts give the same weighted scalar once the two-marked
evaluation cycles have been identified with the corresponding multiples of the boundaries.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst

/-- Singular cohomology with coefficients in a field, as a module over that field. -/
abbrev SingularCohomologyOver (K : Type) [Field K] (X : TopCat.{0}) (n : ℕ) :=
  X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n

local notation "trineSpace" => TopCat.of TrineLevel
local notation "intCoeffs" => ModuleCat.of ℤ ℤ
local notation "modTwoCoeffs" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The target of the two-marked evaluation cycle through a point of the trine. -/
abbrev TrineModTwoH₁ :=
  ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj modTwoCoeffs).obj trineSpace

private def liftIntegralCoefficients :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj intCoeffs).obj trineSpace ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj trineSpace :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.symm).app trineSpace

private def unliftModTwoCoefficients :
    (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).obj
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
          (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).obj trineSpace) ≅
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).obj TrineModTwoH₁ :=
  (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).mapIso
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app trineSpace)

private def trineReduction :=
  liftIntegralCoefficients.hom ≫ (trineSpace).singularHomologyReductionModTwo 1 ≫
    ((trineSpace).singularHomologyModTwoIso 1).hom ≫ unliftModTwoCoefficients.hom

private abbrev trineIntegralH₁Equiv :=
  singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree

private theorem trineReduction_injective : Function.Injective trineReduction := by
  refine unliftModTwoCoefficients.toLinearEquiv.injective.comp
    (((trineSpace).singularHomologyModTwoIso 1).toLinearEquiv.injective.comp
      (Function.Injective.comp ?_ liftIntegralCoefficients.toLinearEquiv.injective))
  change Function.Injective ((trineSpace).singularHomologyReductionModTwo 1).hom
  rw [← LinearMap.ker_eq_bot, TopCat.ker_singularHomologyReductionModTwo]
  apply eq_bot_iff.mpr
  rintro x ⟨y, rfl⟩
  rw [Submodule.mem_bot, LinearMap.lsmul_apply]
  let e := liftIntegralCoefficients.toLinearEquiv.symm.trans trineIntegralH₁Equiv
  apply e.injective
  rw [e.map_zero]
  exact (e.map_smul (2 : ℤ) y).trans
    ((show ∀ a : ZMod 2, (2 : ℤ) • a = 0 by decide) (e y))

private theorem trineReduction_surjective : Function.Surjective trineReduction :=
  unliftModTwoCoefficients.toLinearEquiv.surjective.comp
    (((trineSpace).singularHomologyModTwoIso 1).toLinearEquiv.surjective.comp
      (((trineSpace).surjective_singularHomologyReductionModTwo_one).comp
        liftIntegralCoefficients.toLinearEquiv.surjective))

/-- The boundary of `Bᵢ` in singular homology, reduced along `ℤ → ZMod 2`. -/
def trineDiscBoundaryModTwo (i : Fin 3) : TrineModTwoH₁ :=
  trineReduction ((trinePair.singularHomologyδ intCoeffs 2 1).hom (trineDiagonalBasis i))

/-- Each of the three integral disc boundaries survives reduction modulo two. -/
theorem trineDiscBoundaryModTwo_ne_zero (i : Fin 3) : trineDiscBoundaryModTwo i ≠ 0 := by
  intro h
  have hi := trineReduction_injective (h.trans (map_zero trineReduction.hom).symm)
  have he := congrArg trineIntegralH₁Equiv hi
  rw [trineDiagonalBasis_boundary_generator, map_zero] at he
  exact one_ne_zero he

private theorem trineModTwoH₁_eq_zero_or_boundary (i : Fin 3) (x : TrineModTwoH₁) :
    x = 0 ∨ x = trineDiscBoundaryModTwo i := by
  obtain ⟨y, hy⟩ := trineReduction_surjective x
  rw [← hy]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (trineIntegralH₁Equiv y) with h | h
  · exact Or.inl ((congrArg trineReduction (trineIntegralH₁Equiv.injective
      (h.trans (map_zero trineIntegralH₁Equiv).symm))).trans (map_zero trineReduction.hom))
  · exact Or.inr (congrArg trineReduction (trineIntegralH₁Equiv.injective
      (h.trans (trineDiagonalBasis_boundary_generator i).symm)))

/-- The mod-two degree-one generator evaluates to one on each disc boundary. -/
theorem trine_kronecker_discBoundaryModTwo (i : Fin 3)
    (a : SingularCohomologyOver (ZMod 2) trineSpace 1) (ha : a ≠ 0) :
    (trineSpace).singularKronecker (ZMod 2) 1 a (trineDiscBoundaryModTwo i) = 1 := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide)
    ((trineSpace).singularKronecker (ZMod 2) 1 a (trineDiscBoundaryModTwo i)) with h | h
  · exfalso
    apply ha
    apply ((trineSpace).singularCohomologyDualEquiv (k := ZMod 2) 1).injective
    rw [map_zero]
    ext x
    rw [TopCat.singularCohomologyDualEquiv_apply]
    rcases trineModTwoH₁_eq_zero_or_boundary i x with hx | hx
    · simp [hx]
    · simpa only [hx, LinearMap.zero_apply] using h
  · exact h

section Weights

variable {K : Type} [Field K] [CharP K 2]

/-- The weight of a positive trine basis disc, using the actual relative cohomology lift. -/
@[expose]
def trineDiscWeight [IsAlgClosed K] {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (i : Fin 3) : K :=
  ↑(Additive.toMul (β.evaluate (trineDiagonalBasis i)) : Kˣ)

/-- Every lift of the compatible ambient trine background has zero sum of the disc weights. -/
theorem trineDiscWeight_sum_eq_zero [IsAlgClosed K] {q : Fin 3 → Kˣ}
    (hq : ∑ i, ((q i : K)⁻¹) = 0)
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q)) :
    ∑ i, trineDiscWeight β i = 0 := by
  obtain ⟨b, hb, β', _, he⟩ := exists_trineBackgroundBrane q hq
  have h : β = β' := Subtype.ext
    (injective_trineRelativeBackground_to_absolute (β.property.trans β'.property.symm))
  subst β'
  simpa only [trineDiscWeight, he, toMul_ofMul] using hb

/-- Equal mod-two counts cancel against weights whose sum is zero. -/
theorem sum_weightedTrineCounts_eq_zero (b : Fin 3 → K) (hb : ∑ i, b i = 0)
    (n : Fin 3 → ZMod 2) (hn : ∀ i, n i = n 0) :
    ∑ i, ZMod.castHom (dvd_refl 2) K (n i) * b i = 0 := by
  simp only [hn, ← Finset.mul_sum, hb, mul_zero]

/-- If the nullary operation is the weighted Maslov-two count times the fundamental class
(in the cohomological convention, its degree-zero dual), it vanishes for equal counts. -/
theorem trine_weightedCurvature_eq_zero (b : Fin 3 → K) (hb : ∑ i, b i = 0)
    (n : Fin 3 → ZMod 2) (hn : ∀ i, n i = n 0)
    {M : Type*} [AddCommGroup M] [Module K M] (e m₀ : M)
    (hcount : m₀ = (∑ i, ZMod.castHom (dvd_refl 2) K (n i) * b i) • e) : m₀ = 0 := by
  rw [hcount, sum_weightedTrineCounts_eq_zero b hb n hn, zero_smul]

/-- Pairing the two-marked evaluation cycles with the degree-one generator recovers the
unweighted evaluation counts, so the weighted first differential on that generator is zero. -/
theorem trine_weightedFirstDifferentialCoefficient_eq_zero
    (b : Fin 3 → K) (hb : ∑ i, b i = 0) (n : Fin 3 → ZMod 2) (hn : ∀ i, n i = n 0)
    (a : SingularCohomologyOver (ZMod 2) trineSpace 1) (ha : a ≠ 0)
    (ev : Fin 3 → TrineModTwoH₁) (hev : ∀ i, ev i = n i • trineDiscBoundaryModTwo i) :
    ∑ i, ZMod.castHom (dvd_refl 2) K ((trineSpace).singularKronecker (ZMod 2) 1 a (ev i)) *
      b i = 0 := by
  simpa only [hev, map_smul, trine_kronecker_discBoundaryModTwo _ a ha, smul_eq_mul, mul_one]
    using sum_weightedTrineCounts_eq_zero b hb n hn

end Weights

end JainFirst
