module

public import JainFirst.Unconditional.Polygon.Index.GraphDiscWinding
public import JainFirst.ClosedLabelledMaslovComparison
import JainFirst.Pairwise.NativeGraphCoefficientTopology

/-!
# The selected winding on closed graph classes

The chord sections chosen for the selected index determine its open-class
normalization. A closed class has the same value in the squared determinant
bundle and in the common graph Maslov evaluation by their disc restrictions.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst.Unconditional.Polygon.Index

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hc : G.Cubic)

theorem roundGraphWinding_eq_graphPolygonMaslov_of_closed
    (B : (PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G)).ker) :
    roundGraphWinding G φ B.val = graphPolygonMaslov G hc B.val := by
  classical
  have hExact :
      (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of (Dart E → UnitSphere)))
        (ModuleCat.of ℤ ℤ)).ExactAt 1 :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      Pairwise.GraphCoefficients.ambient_homologyOne_zero
  exact StripCompactness.labelledHom_eq_on_closed_of_disc
    (X := TopCat.of (Dart E → UnitSphere)) (A := ℤ) (V2.decoratedLabels G) none
    hExact (roundGraphWinding G φ) (graphPolygonMaslov G hc)
    (fun j β ↦ (roundGraphWinding_disc_eq_decoratedMaslov G φ hc j β).trans
      (graphPolygonMaslov_disc G hc j β).symm) B.val B.property

end JainFirst.Unconditional.Polygon.Index
