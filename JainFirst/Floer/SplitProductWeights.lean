module

public import JainFirst.BackgroundBrane

/-!
# Actual relative background weights on a product

Given the two projections as maps of pairs, the product brane is the sum of the two
pullbacks in additive notation. Naturality and linearity of the Kronecker pairing
prove multiplicativity on every relative homology class, without claiming that the
relative homology group itself is a product. For open-ended polygon classes a common
choice of end normalization is still required; the ordinary relative pairing alone
does not fix that choice.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst.Floer.SplitProduct

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The first actual projection of product pairs. -/
def pairFst {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (L : Set M) (K : Set N) :
    TopPair.ofSubset (X := TopCat.of (M × N)) (L ×ˢ K) ⟶
      TopPair.ofSubset (X := TopCat.of M) L := by
  refine TopPair.ofHom (TopCat.ofHom (ContinuousMap.fst : C(M × N, M)))
    (TopCat.ofHom ⟨fun p ↦ ⟨p.val.1, p.property.1⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩) ?_
  ext p
  rfl

/-- The second actual projection of product pairs. -/
def pairSnd {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (L : Set M) (K : Set N) :
    TopPair.ofSubset (X := TopCat.of (M × N)) (L ×ˢ K) ⟶
      TopPair.ofSubset (X := TopCat.of N) K := by
  refine TopPair.ofHom (TopCat.ofHom (ContinuousMap.snd : C(M × N, N)))
    (TopCat.ofHom ⟨fun p ↦ ⟨p.val.2, p.property.2⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩) ?_
  ext p
  rfl

variable {P A B : TopPair.{0}} {C : ModuleCat.{0} ℤ}
  {a : CohomologyTwo C A.fst} {b : CohomologyTwo C B.fst}

/-- The actual product background brane, using any supplied pair projections. -/
def productBrane (f : P ⟶ A) (g : P ⟶ B)
    (α : BackgroundBrane A C a) (β : BackgroundBrane B C b) :
    BackgroundBrane P C
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 a +
        TopCat.singularCohomologyMap (TopPair.Hom.fst g) 2 b) :=
  ⟨(α.pullback f).val + (β.pullback g).val, by
    rw [map_add, (α.pullback f).property, (β.pullback g).property]⟩

/-- Evaluation of the product lift is the sum of the two projected evaluations. -/
theorem productBrane_evaluate (f : P ⟶ A) (g : P ⟶ B)
    (α : BackgroundBrane A C a) (β : BackgroundBrane B C b)
    (z : ↥(P.singularHomology Zₘ 2)) :
    (productBrane f g α β).evaluate z =
      α.evaluate (TopPair.singularHomologyMap f Zₘ 2 z) +
        β.evaluate (TopPair.singularHomologyMap g Zₘ 2 z) := by
  change (P.singularKronecker ℤ 2 ((α.pullback f).val + (β.pullback g).val)).hom z = _
  rw [map_add]
  change (α.pullback f).evaluate z + (β.pullback g).evaluate z = _
  rw [BackgroundBrane.evaluate_pullback, BackgroundBrane.evaluate_pullback]

/-- In multiplicative coefficient notation, actual relative weights multiply. -/
theorem productBrane_weight {K : Type} [Field K]
    {a : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) A.fst}
    {b : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) B.fst}
    (f : P ⟶ A) (g : P ⟶ B)
    (α : BackgroundBrane A (ModuleCat.of ℤ (Additive Kˣ)) a)
    (β : BackgroundBrane B (ModuleCat.of ℤ (Additive Kˣ)) b)
    (z : ↥(P.singularHomology Zₘ 2)) :
    Additive.toMul (show Additive Kˣ from (productBrane f g α β).evaluate z) =
      Additive.toMul (show Additive Kˣ from
        α.evaluate (TopPair.singularHomologyMap f Zₘ 2 z)) *
      Additive.toMul (show Additive Kˣ from
        β.evaluate (TopPair.singularHomologyMap g Zₘ 2 z)) := by
  rw [productBrane_evaluate]
  rfl

end JainFirst.Floer.SplitProduct
