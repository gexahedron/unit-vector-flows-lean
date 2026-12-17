module

public import JainFirst.ProjectiveTrine

/-!
# The cup square on the trine

The homeomorphism with real projective three-space transports the nonvanishing of the
mod-two cup square from Tau Ceti's cellular calculation.
-/

public section

open CategoryTheory TauCeti
open scoped MonoidalCategory

namespace JainFirst

local notation "𝔽₂" => ZMod 2

/-- Every nonzero mod-two degree-one class of the trine has nonzero cup square. -/
theorem trine_singularCup_self_eq_zero_iff
    {w : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} 𝔽₂))
      𝔽₂ (𝟙_ (ModuleCat.{0} 𝔽₂)) 1} :
    (TopCat.of TrineLevel).singularCup 𝔽₂ (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w = 0 ↔
      w = 0 := by
  let e : TopCat.of TrineLevel ≅ TopCat.of (RealProjectiveSpace 3) :=
    TopCat.isoOfHomeo trineHomeomorphRealProjectiveThree
  let F := singularCohomologyFunctor (𝟙_ (ModuleCat.{0} 𝔽₂)) 𝔽₂ (𝟙_ (ModuleCat.{0} 𝔽₂))
  let φ : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} 𝔽₂))
      𝔽₂ (𝟙_ (ModuleCat.{0} 𝔽₂)) 1 ≅
    (TopCat.of (RealProjectiveSpace 3)).singularCohomology (𝟙_ (ModuleCat.{0} 𝔽₂))
      𝔽₂ (𝟙_ (ModuleCat.{0} 𝔽₂)) 1 := (F 1).mapIso e.symm.op
  constructor
  · intro h
    apply φ.toLinearEquiv.injective
    rw [map_zero]
    apply (RealProjectiveSpace.singularCup_self_eq_zero_iff (N := 3) (by decide)).mp
    change (TopCat.of (RealProjectiveSpace 3)).singularCup 𝔽₂ (λ_ _).inv (λ_ _).hom
      1 1 2 rfl (TopCat.singularCohomologyMap e.inv 1 w) (TopCat.singularCohomologyMap e.inv 1 w) = 0
    rw [TopCat.singularCup_naturality, h]
    exact map_zero _
  · rintro rfl
    simp

end JainFirst
