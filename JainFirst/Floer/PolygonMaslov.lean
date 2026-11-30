module

public import JainFirst.Floer.PolygonFilling
public import JainFirst.RelativeEvaluation
import all JainFirst.RelativeLineWinding

/-!
# Relative Maslov evaluation for strips and polygons

The label-wise relative classes are the winding-normalized Euler classes of
the squared determinant line. The common evaluation extends the relative
pairings to classes with chord ends. The choice of extension gives the
normalization at those ends.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti

namespace JainFirst.Floer

local instance : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

variable {M : Type} [TopologicalSpace M] {F : M → Type}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)]
  [TopologicalSpace (TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The winding-normalized Euler class of the squared determinant section on a label. -/
def determinantMaslovClass {L : Set M}
    (s : TopPair.ofSubset (X := TopCat.of M) L ⟶ thomPair ℂ F) :
    (TopPair.ofSubset (X := TopCat.of M) L).singularCohomology Zₘ ℤ Zₘ 2 :=
  TopPair.singularCohomologyMap s 2 complexLineWindingThomClass

/-- The relative pairing with the determinant class is the section winding. -/
theorem determinantMaslovClass_pairing {L : Set M}
    (s : TopPair.ofSubset (X := TopCat.of M) L ⟶ thomPair ℂ F) (B : DiscClass L) :
    ((TopPair.ofSubset (X := TopCat.of M) L).singularKronecker ℤ 2
      (determinantMaslovClass s)).hom B = complexLineSectionWinding s B := by
  simpa only [determinantMaslovClass, complexLineSectionWinding, complexLineThomWinding] using
    (ConcreteCategory.congr_hom
      (TopPair.singularKronecker_naturality s ℤ 2 complexLineWindingThomClass) B)

variable {O : Type} {X : TopCat.{0}} (L : O → Set X) {χ : CohomologyTwo Zₘ X}

/-- The integral Maslov evaluation with the common chord normalization. Its arguments are
the relative Euler lifts of the absolute squared determinant class on each label. -/
def polygonMaslovEvaluation
    (lift : ∀ j, BackgroundBrane (TopPair.ofSubset (X := X) (L j)) Zₘ χ) :
    PolygonClass X L →ₗ[ℤ] ↥Zₘ :=
  PolygonClass.evaluate (X := X) (M := Zₘ) (χ := χ) L lift

/-- The common Maslov evaluation agrees with the relative pairing on each disc class. -/
theorem polygonMaslovEvaluation_disc
    (lift : ∀ j, BackgroundBrane (TopPair.ofSubset (X := X) (L j)) Zₘ χ)
    (j : O) (B : ↥((TopPair.ofSubset (X := X) (L j)).singularHomology Zₘ 2)) :
    polygonMaslovEvaluation L lift (PolygonClass.disc L j B) = (lift j).evaluate B :=
  PolygonClass.evaluate_disc (X := X) (M := Zₘ) (χ := χ) L lift j B

end JainFirst.Floer
