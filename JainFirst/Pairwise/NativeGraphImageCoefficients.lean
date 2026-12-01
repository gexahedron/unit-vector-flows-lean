module

public import JainFirst.Pairwise.NativeGraphCylinder
public import JainFirst.Pairwise.HomeomorphCoefficientTransport

/-! One integral coefficient system after replacing the vertex Lagrangian by
its image under an ambient homeomorphism homotopic to the identity. All edge
stages remain the original graph subsets. The image condition is transported
through the actual inverse map of pairs, over the unchanged graph background. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphCoefficients

open CoefficientTransport
local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (h : Ambient E ≃ₜ Ambient E)
    (H : ContinuousMap.Homotopic (ContinuousMap.id (Ambient E)) (h : C(Ambient E, Ambient E)))

/-- The actual image vertex condition and every unchanged graph edge stage. -/
def imageLabels : Option (Finset E) → Set (Ambient E)
  | none => h '' G.vertexConstraint
  | some s => edgeStage s

abbrev imageLabelPair (j : Option (Finset E)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E)) (imageLabels G h j)

include φ in
/-- Relative first homology remains zero on the actual moved vertex pair and
all unchanged edge stages. -/
theorem imageLabelHomologyOne_zero (j : Option (Finset E)) :
    IsZero ((imageLabelPair G h j).singularHomology Zₘ 1) := by
  cases j with
  | none =>
    exact (vertex_relativeHomologyOne_zero G φ).of_iso
      (TopPair.singularHomologyMapIso Zₘ (imagePairIso G.vertexConstraint h) 1).symm
  | some s => exact stage_relativeHomologyOne_zero s

/-- Transport the vertex lift once; no new choice is made for any edge stage. -/
def imageBranes (j : Option (Finset E)) :
    BackgroundBrane (imageLabelPair G h j) (ModuleCat.of ℤ (E → ℤ))
      (background (E := E)) :=
  match j with
  | none => imageBrane G.vertexConstraint h H (branes G φ none)
  | some s => branes G φ (some s)

/-- The image vertex character uses the actual inverse map, while each stage keeps
its original integral pole and diagonal degrees. -/
def imageLabelDegrees (j : Option (Finset E)) :
    (imageLabelPair G h j).singularHomology Zₘ 2 ⟶ ModuleCat.of ℤ (E → ℤ) :=
  match j with
  | none => TopPair.singularHomologyMap (imagePairIso G.vertexConstraint h).inv Zₘ 2 ≫
      vertexDegrees G φ
  | some s => stageDegrees s

/-- The transported relative lifts evaluate by the constructed image characters. -/
theorem imageBranes_evaluate (j : Option (Finset E))
    (B : ↥((imageLabelPair G h j).singularHomology Zₘ 2)) :
    (imageBranes G φ h H j).evaluate B = imageLabelDegrees G φ h j B := by
  cases j with
  | none =>
    change (imageBrane G.vertexConstraint h H (branes G φ none)).evaluate B = _
    rw [imageBrane_evaluate]
    exact branes_evaluate G φ none _
  | some s => exact branes_evaluate G φ (some s) B

include H in
/-- The same integer ambient restriction holds for the image vertex and every stage. -/
theorem imageLabelDegrees_absolute (j : Option (Finset E)) :
    (imageLabelPair G h j).singularHomologyπ Zₘ 2 ≫ imageLabelDegrees G φ h j =
      ambientDegrees := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change imageLabelDegrees G φ h j
    ((imageLabelPair G h j).singularHomologyπ Zₘ 2 a) = ambientDegrees a
  rw [← imageBranes_evaluate G φ h H, BackgroundBrane.evaluate_absolute]
  exact ConcreteCategory.congr_hom
    (IntegralCoefficients.ambientBackground_kronecker (TopCat.of (Ambient E))
      (ModuleCat.of ℤ (E → ℤ)) ambient_homologyOne_zero ambientDegrees) a

/-- A single labelled evaluation for the actual image vertex and all graph stages. -/
def imagePolygonDegrees :
    PolygonClass (TopCat.of (Ambient E)) (imageLabels G h) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (Ambient E)) (M := ModuleCat.of ℤ (E → ℤ))
    (χ := background) (imageLabels G h) (imageBranes G φ h H)

/-- The image coefficient system retains the explicitly transported disc characters. -/
theorem imagePolygonDegrees_disc (j : Option (Finset E))
    (B : ↥((imageLabelPair G h j).singularHomology Zₘ 2)) :
    imagePolygonDegrees G φ h H
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (imageLabels G h) j B) =
      imageLabelDegrees G φ h j B := by
  rw [imagePolygonDegrees, PolygonClass.evaluate_disc, imageBranes_evaluate]

/-- Sphere weights remain those of the original graph coefficient system. -/
theorem imagePolygonDegrees_absolute (a : IntegralSecondHomology (Ambient E)) :
    imagePolygonDegrees G φ h H
        (PolygonClass.absolute (X := TopCat.of (Ambient E)) (imageLabels G h) a) =
      ambientDegrees a := by
  erw [imagePolygonDegrees, PolygonClass.evaluate_absolute]
  exact ConcreteCategory.congr_hom
    (IntegralCoefficients.ambientBackground_kronecker (TopCat.of (Ambient E))
      (ModuleCat.of ℤ (E → ℤ)) ambient_homologyOne_zero ambientDegrees) a

/-- Integer exponents for the moved-boundary pairs, before a circulation is chosen. -/
def imagePolygonExponent :
    PolygonClass (TopCat.of (Ambient E)) (imageLabels G h) →ₗ[ℤ] (E → ℤ) :=
  -imagePolygonDegrees G φ h H

end JainFirst.Pairwise.GraphCoefficients
