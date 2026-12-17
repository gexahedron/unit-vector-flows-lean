module

public import JainFirst.BackgroundCohomologyCore
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# Background branes and relative evaluation

A brane is a relative lift of a singular degree-two background. The long exact
sequence identifies the ambiguity of the lift, and the Kronecker pairing gives
its evaluation on integral relative cycles.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- A background brane is a relative cohomology class lifting the given background. -/
abbrev BackgroundBrane (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (χ : CohomologyTwo M P.fst) :=
  {β : P.singularCohomology Zₘ ℤ M 2 // P.singularCohomologyπ Zₘ ℤ M 2 β = χ}

namespace BackgroundBrane

variable {P Q : TopPair.{0}} {M : ModuleCat.{0} ℤ}
  {χ : CohomologyTwo M P.fst}

/-- A brane exists exactly when the background restricts to zero on the subspace. -/
theorem nonempty_iff : Nonempty (BackgroundBrane P M χ) ↔
    TopCat.singularCohomologyMap P.map 2 χ = 0 := by
  constructor
  · rintro ⟨⟨β, rfl⟩⟩
    exact ConcreteCategory.congr_hom (P.singularCohomologyπ_comp_singularCohomologyMap Zₘ ℤ M 2) β
  · intro h
    obtain ⟨β, hβ⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_space Zₘ ℤ M 2) χ h
    exact ⟨⟨β, hβ⟩⟩

/-- Two relative lifts of the same background differ by the connecting image of a class
in degree one on the subspace. -/
theorem sub_eq_connecting (β γ : BackgroundBrane P M χ) :
    ∃ a : P.snd.singularCohomology Zₘ ℤ M 1,
      P.singularCohomologyδ Zₘ ℤ M 1 2 rfl a = β.val - γ.val := by
  exact (ShortComplex.moduleCat_exact_iff _).1
    (P.singularCohomology_exact_relative Zₘ ℤ M 1 2 rfl) _
    (by change P.singularCohomologyπ Zₘ ℤ M 2 (β.val - γ.val) = 0
        rw [map_sub, β.property, γ.property, sub_self])

/-- Kronecker evaluation of a brane on degree-two integral relative homology. -/
abbrev evaluate (β : BackgroundBrane P M χ) : ↥(P.singularHomology Zₘ 2) →ₗ[ℤ] M :=
  (P.singularKronecker (R := Zₘ) (M := M) ℤ 2 β.val).hom

/-- On the image of absolute homology, a brane evaluates as its absolute background. -/
theorem evaluate_absolute (β : BackgroundBrane P M χ)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj P.fst) :
    β.evaluate (P.singularHomologyπ Zₘ 2 z) = (P.fst.singularKronecker ℤ 2 χ).hom z := by
  have h := P.singularKronecker_singularCohomologyπ ℤ 2 β.val
  rw [β.property] at h
  exact ConcreteCategory.congr_hom h.symm z

/-- Pull back the background and its brane along a map of pairs. -/
def pullback {χ' : CohomologyTwo M Q.fst} (β : BackgroundBrane Q M χ') (f : P ⟶ Q) :
    BackgroundBrane P M (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 χ') :=
  ⟨TopPair.singularCohomologyMap f 2 β.val, by
    rw [← ModuleCat.comp_apply, ← TopPair.singularCohomologyπ_naturality,
      ModuleCat.comp_apply, β.property]⟩

/-- Pulling back a brane and pushing forward a relative class give the same evaluation. -/
theorem evaluate_pullback {χ' : CohomologyTwo M Q.fst} (β : BackgroundBrane Q M χ')
    (f : P ⟶ Q) (z : ↥(P.singularHomology Zₘ 2)) :
    (β.pullback f).evaluate z = β.evaluate (TopPair.singularHomologyMap f Zₘ 2 z) :=
  ConcreteCategory.congr_hom (TopPair.singularKronecker_naturality f ℤ 2 β.val) z

end BackgroundBrane

end JainFirst
