module

public import JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement
public import JainFirst.Pairwise.NativeVertexDoubleLift
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Unconditional.Polygon.Index.TorusMaslov
public import JainFirst.Unconditional.Polygon.Index.GraphMaslov
import all JainFirst.Unconditional.Polygon.Index.TorusMaslov
import all JainFirst.Unconditional.Polygon.Index.GraphMaslov
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Actual full-vertex determinant winding and the original graph degrees

SOURCE-ONLY, UNCOMPILED. The first two imports are contained draft modules.
The actual global torus hemisphere calibration is reused from TorusMaslov.
The common actual determinant core gives agreement on ambient images, and
the actual vertex support has doubled ambient lifts. Integer cancellation
therefore determines its relative winding. No numerical Maslov, index, Chern
or energy identity is supplied as a premise. Arbitrary stage restrictions
and all broad degree-energy/continuation scopes remain separate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "X₀" => TopCat.of (Dart E → UnitSphere)
local notation "T" => TopPair.ofSubset (X := X₀) (cliffordTorus (Dart E))

omit [DecidableEq E] in
/-- Reuse the already proved actual global hemisphere calculation. Its
calibration needs no chosen Maslov homomorphism or cubic proof argument. -/
private theorem actualTorusWinding_eq_existingMaslov
    (B : DiscClass (M := Dart E → UnitSphere) (cliffordTorus (Dart E))) :
    complexLineSectionWinding (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none)
      (TopPair.singularHomologyMap
        (JainFirst.Unconditional.Polygon.Index.graphTorusRelabel G none potential_decoration_none) Zₘ 2 B) =
      V3.torusMaslov (PaperFaithful.torusCoordinates (E := E))
        V3.TorusCoordinates_holds B := by
  have h := JainFirst.Unconditional.Polygon.Index.braneDiscWinding_torus G φ none potential_decoration_none
  exact (ConcreteCategory.congr_hom h B).trans (JainFirst.Unconditional.Polygon.Index.roundTorusMaslovHom_apply B)

omit [DecidableEq E] in
/-- The old actual torus determinant has the original fixed degree value on
ambient classes. The support relabelling acts as identity on the ambient. -/
theorem actualTorusWinding_absolute_eq_graphDegrees
    (A : IntegralSecondHomology (Dart E → UnitSphere)) :
    complexLineSectionWinding (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none)
      ((TopPair.ofSubset (X := X₀) (V2.decoratedLabels G none)).singularHomologyπ Zₘ 2 A) =
      2 * ∑ e, ambientDegrees A e := by
  let r := JainFirst.Unconditional.Polygon.Index.graphTorusRelabel G none potential_decoration_none
  have hrπ : TopPair.singularHomologyMap r Zₘ 2 ((T).singularHomologyπ Zₘ 2 A) =
      (TopPair.ofSubset (X := X₀) (V2.decoratedLabels G none)).singularHomologyπ Zₘ 2 A := by
    have hr : (T).singularHomologyπ Zₘ 2 ≫ TopPair.singularHomologyMap r Zₘ 2 =
        (TopPair.ofSubset (X := X₀) (V2.decoratedLabels G none)).singularHomologyπ Zₘ 2 := by
      dsimp only [r, JainFirst.Unconditional.Polygon.Index.graphTorusRelabel]
      exact TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id
        (R := Zₘ) (X := X₀) _ 2
    exact ConcreteCategory.congr_hom hr A
  let f : T ⟶ stagePair (∅ : Finset E) := JainFirst.Unconditional.Polygon.Index.supportMap edgeStage_empty.symm
  have hπ : TopPair.singularHomologyMap f Zₘ 2 ((T).singularHomologyπ Zₘ 2 A) =
      (stagePair (∅ : Finset E)).singularHomologyπ Zₘ 2 A := by
    have hm : (T).singularHomologyπ Zₘ 2 ≫ TopPair.singularHomologyMap f Zₘ 2 =
        (stagePair (∅ : Finset E)).singularHomologyπ Zₘ 2 := by
      dsimp only [f, JainFirst.Unconditional.Polygon.Index.supportMap]
      exact TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id
        (R := Zₘ) (X := X₀) _ 2
    exact ConcreteCategory.congr_hom hm A
  have hdeg := ConcreteCategory.congr_hom (stageDegrees_absolute (∅ : Finset E)) A
  calc
    _ = complexLineSectionWinding
          (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none)
          (TopPair.singularHomologyMap r Zₘ 2 ((T).singularHomologyπ Zₘ 2 A)) :=
      congrArg (fun c ↦ complexLineSectionWinding
        (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none) c) hrπ.symm
    _ = V3.torusMaslov (PaperFaithful.torusCoordinates (E := E))
          V3.TorusCoordinates_holds ((T).singularHomologyπ Zₘ 2 A) :=
      actualTorusWinding_eq_existingMaslov G φ _
    _ = 2 * ∑ e, stageDegrees (∅ : Finset E)
          (TopPair.singularHomologyMap f Zₘ 2 ((T).singularHomologyπ Zₘ 2 A)) e :=
      JainFirst.Unconditional.Polygon.Index.torusMaslov_eq_two_sum_degrees _
    _ = 2 * ∑ e, ambientDegrees A e := by
      rw [hπ]
      rw [show stageDegrees (∅ : Finset E)
        ((stagePair (∅ : Finset E)).singularHomologyπ Zₘ 2 A) = ambientDegrees A from hdeg]

/-- Both sides read the same positive-normalized Thom class of the same
actual squared tangent determinant core on the same ambient cycle. -/
theorem mixedStageVertexMaslov_absolute_eq_actualTorusWinding
    (A : IntegralSecondHomology (Dart E → UnitSphere)) :
    mixedStageDiscMaslov G φ none ((vertexPair G).singularHomologyπ Zₘ 2 A) =
      complexLineSectionWinding (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none)
        ((TopPair.ofSubset (X := X₀) (V2.decoratedLabels G none)).singularHomologyπ Zₘ 2 A) := by
  exact complexLineSectionWinding_absolute_agreement (X := X₀)
    (squaredDeterminantCore (sphereProductComplexTangentCore (Dart E)))
    G.vertexConstraint (V2.decoratedLabels G none)
    (mixedStageDeterminantSquareSection G φ none) (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantSection G φ none)
    (continuous_mixedStageDeterminantSquareSection G φ none)
    (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantSection_continuous G φ none)
    (mixedStageDeterminantSquareSection_ne_zero G φ none)
    (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantSection_ne_zero G φ none) A

/-- The actual full-vertex relative Maslov integer equals twice the sum of
the original graph degrees, on the same actual integral relative class. -/
theorem mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees
    (a : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) :
    mixedStageDiscMaslov G φ none a = 2 * ∑ e, vertexDegrees G φ a e := by
  obtain ⟨A, hA⟩ := NativeVertexSupport.nativeVertex_relative_double_lifts G φ a
  have h := (mixedStageVertexMaslov_absolute_eq_actualTorusWinding G φ A).trans
    (actualTorusWinding_absolute_eq_graphDegrees G φ A)
  have hd := ConcreteCategory.congr_hom (vertexDegrees_absolute G φ) A
  have hsum : (∑ e, ambientDegrees A e) = 2 * ∑ e, vertexDegrees G φ a e := by
    change vertexDegrees G φ ((vertexPair G).singularHomologyπ Zₘ 2 A) = ambientDegrees A at hd
    rw [← hd, hA]
    simp only [map_nsmul, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
  rw [hA, map_nsmul, hsum] at h
  simp only [nsmul_eq_mul] at h
  omega

end JainFirst.Pairwise
