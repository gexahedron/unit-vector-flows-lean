module

public import JainFirst.Pairwise.NativeGraphClosedArea
public import JainFirst.Pairwise.MixedStageDiscClassDifference

/-!
# Actual mixed-strip class area in the original full graph family

The original compactified strip, its complete ordered chord paths, both
physical boundary supports and the triangle orientation are retained. The
existing native pair-class map only names its two labels in the original
vertex-and-all-stages family. Its closed signed difference therefore has the
physical product-form area normalization proved for that exact family.

This is a class-area attachment. It does not identify this area with strip
energy. The latter requires an actual cap/integration comparison for the
different native boundary models and the actual zero-H endpoint geometry.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphCoefficients.NativeGraphArea

open Floer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Restrict the original full-family physical area to the native two-label
class, using the existing identity-on-ambient map with distinct side labels. -/
def graphNativeStripClassArea (s : Finset E) :
    PolygonClass (TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) →ₗ[ℤ] ℝ :=
  (graphFamilyArea G φ).comp (mixedStagePairClassMap G s).hom

/-- The same original native graph character on that exact strip class. -/
def graphNativeStripTotalDegree (s : Finset E) :
    PolygonClass (TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) →ₗ[ℤ] ℤ :=
  (graphFamilyTotalDegree G φ).comp (mixedStagePairClassMap G s).hom

variable {P : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input output : mixedStageChord G P s}

/-- The literal original closed signed strip difference has physical area
`2π` times its existing graph degree. Entire chord paths cancel, so no
constant-end or zero-H hypothesis is introduced for this class statement. -/
theorem graphFamilyArea_mixedStageClosedStripDifference (u v : Strip P input output) :
    graphFamilyArea G φ (mixedStageClosedStripDifference G u v).val =
      (2 * Real.pi) *
        (graphFamilyTotalDegree G φ (mixedStageClosedStripDifference G u v).val : ℝ) :=
  graphFamilyArea_eq_two_pi_mul_totalDegree G φ _
    (mixedStageClosedStripDifference G u v).property

/-- Exact area difference for the same original native compactified classes
and their same complete ordered chords, expressed before any energy bridge. -/
theorem graphNativeStripClassArea_sub_eq_two_pi_mul_degree_sub
    (u v : Strip P input output) :
    graphNativeStripClassArea G φ s u.polygonClass -
        graphNativeStripClassArea G φ s v.polygonClass =
      (2 * Real.pi) *
        ((graphNativeStripTotalDegree G φ s u.polygonClass -
          graphNativeStripTotalDegree G φ s v.polygonClass : ℤ) : ℝ) := by
  have hb :
      PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere)) (mixedStageLabels G)
          (mixedStagePairClassMap G s u.polygonClass) =
        PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere)) (mixedStageLabels G)
          (mixedStagePairClassMap G s v.polygonClass) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, ← mixedStageClosedStripDifference_val_eq_native]
    exact (mixedStageClosedStripDifference G u v).property
  exact graphFamilyArea_sub_eq_two_pi_mul_degree_sub G φ
      (mixedStagePairClassMap G s u.polygonClass)
      (mixedStagePairClassMap G s v.polygonClass) hb

end JainFirst.Pairwise.GraphCoefficients.NativeGraphArea
