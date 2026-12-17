module

public import JainFirst.Pairwise.GraphVertexRoundPotential
import all JainFirst.Pairwise.GraphVertexRoundPotential
import all JainFirst.Pairwise.NativeGraphBackground
import all JainFirst.Pairwise.IntegralCoefficientAssembly
import all JainFirst.Pairwise.CanonicalDoubleWeights
import all TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# The original graph branes after circulation specialization

The unit-valued background and all boundary branes below are the literal
coefficient images of the already constructed integer-valued graph classes.
Their evaluation is the same inverse-circulation monomial used by the native
stage coefficients. Thus the original `Floer.discPotential` at the graph
vertex boundary is exactly the complete round-disc sum already computed.

No additional cohomological lift or equality of coefficient systems is an
input. The remaining geometric calibration of `vertexMaslov` and the selected
ordinary family's boundary structure is unchanged.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {K : Type} [Field K]

/-- The literal inverse-circulation character on the original integer edge
degree lattice. Its coefficients stay in the original field. -/
def degreeUnitCharacter (f : E → Kˣ) :
    ModuleCat.of ℤ (E → ℤ) ⟶ ModuleCat.of ℤ (Additive Kˣ) :=
  ModuleCat.ofHom
    ((CanonicalDoubleWeights.sphereRootCharacter f).toIntLinearMap.comp (-LinearMap.id))

/-- Specialize the actual original common background by the same coefficient
map on its singular cochains. -/
def unitBackground (f : E → Kˣ) :
    CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of (Ambient E)) :=
  HomologicalComplex.homologyMap
    (((TopCat.toSSet.obj (TopCat.of (Ambient E))).chainComplex Zₘ).linearYonedaObjMap
      ℤ (degreeUnitCharacter f)) 2 (background (E := E))

/-- Every graph boundary gets the coefficient image of its already fixed
integer brane, lifting exactly the same specialized ambient background. -/
def unitBranes (f : E → Kˣ) (j : Option (Finset E)) :
    BackgroundBrane (labelPair G j) (ModuleCat.of ℤ (Additive Kˣ))
      (unitBackground f) :=
  ⟨HomologicalComplex.homologyMap
      (((labelPair G j).singularChainComplex Zₘ).linearYonedaObjMap
        ℤ (degreeUnitCharacter f)) 2 (branes G φ j).val, by
    apply (IntegralCoefficients.ambientKronecker (TopCat.of (Ambient E))
      (ModuleCat.of ℤ (Additive Kˣ)) ambient_homologyOne_zero).injective
    change (labelPair G j).fst.singularKronecker ℤ 2 _ =
      (labelPair G j).fst.singularKronecker ℤ 2 _
    rw [TopPair.singularKronecker_singularCohomologyπ]
    change (labelPair G j).singularHomologyπ Zₘ 2 ≫
        TauCeti.ChainComplex.kronecker ℤ ((labelPair G j).singularChainComplex Zₘ)
          (ModuleCat.of ℤ (Additive Kˣ)) 2 _ = _
    rw [TauCeti.ChainComplex.kronecker_coefficient_naturality]
    change (labelPair G j).singularHomologyπ Zₘ 2 ≫
        (labelPair G j).singularKronecker ℤ 2 (branes G φ j).val ≫ degreeUnitCharacter f =
      (TopCat.of (Ambient E)).singularKronecker ℤ 2 (unitBackground f)
    rw [unitBackground, TopCat.singularKronecker_coefficient_naturality,
      ← Category.assoc, ← TopPair.singularKronecker_singularCohomologyπ,
      (branes G φ j).property]
    rfl⟩

omit [Fintype V] in
/-- The actual coefficient-image brane evaluates by specialization of the
original native graph degree, on every full integral relative class. -/
theorem unitBranes_evaluate (f : E → Kˣ) (j : Option (Finset E))
    (B : ↥((labelPair G j).singularHomology Zₘ 2)) :
    (unitBranes G φ f j).evaluate B = degreeUnitCharacter f (labelDegrees G φ j B) := by
  change (TauCeti.ChainComplex.kronecker ℤ ((labelPair G j).singularChainComplex Zₘ)
    (ModuleCat.of ℤ (Additive Kˣ)) 2
      (HomologicalComplex.homologyMap
        (((labelPair G j).singularChainComplex Zₘ).linearYonedaObjMap
          ℤ (degreeUnitCharacter f)) 2 (branes G φ j).val)).hom B = _
  rw [TauCeti.ChainComplex.kronecker_coefficient_naturality]
  change degreeUnitCharacter f ((branes G φ j).evaluate B) = _
  rw [branes_evaluate]

/-- A lower disc has exactly the original native stage coefficient when
evaluated by the coefficient image of the original graph vertex brane. -/
theorem unitBranes_vertex_weight (s : Finset E) (f : E → Kˣ)
    (B : DiscClass G.vertexConstraint) :
    ((unitBranes G φ f none).evaluate B).toMul =
      stageVertexDiscUnitWeight G φ s f B := by
  rw [unitBranes_evaluate, stageVertexDiscUnitWeight_eq_vertexDegrees]
  rfl

/-- The existing Floer disc-potential definition applied to the coefficient
image of the original graph brane, with its proved finite original fibre. -/
def graphVertexRoundDiscPotential (f : E → Kˣ) (p : G.vertexConstraint) : K :=
  letI : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :=
    Finite.of_equiv (V × Fin 3) (graphVertexMaslovTwoFibreEquiv G φ p).symm
  discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f none)
    (vertexMaslov G φ) p

/-- The genuine `discPotential` consumer agrees with the full native stage
sum, for every stage, point, and set of nonzero edge coefficients. -/
theorem graphVertexRoundDiscPotential_eq_count (s : Finset E) (f : E → Kˣ)
    (p : G.vertexConstraint) :
    graphVertexRoundDiscPotential G φ f p = graphVertexRoundWeightedCount G φ s f p := by
  classical
  let : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :=
    Finite.of_equiv (V × Fin 3) (graphVertexMaslovTwoFibreEquiv G φ p).symm
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (vertexMaslov G φ) p)
  unfold graphVertexRoundDiscPotential discPotential graphVertexRoundWeightedCount
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (fun z : Kˣ ↦ (z : K))
    (unitBranes_vertex_weight G φ s f u.1.val)

/-- The actual coefficient-image graph brane has zero round disc potential
for the same globally conserved edge units. -/
theorem graphVertexRoundDiscPotential_eq_zero [CharP K 2] (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : G.vertexConstraint) : graphVertexRoundDiscPotential G φ f p = 0 := by
  rw [graphVertexRoundDiscPotential_eq_count G φ ∅]
  exact graphVertexRoundWeightedCount_eq_zero G φ ∅ f hflow p

/-- The same already selected generic circulation gives zero potential for
the literal coefficient images of the original graph background and brane. -/
theorem graphVertexRoundDiscPotential_generic_eq_zero (hb : G.Bridgeless)
    (p : G.vertexConstraint) :
    graphVertexRoundDiscPotential G φ (GenericCirculation.circulation G hb) p = 0 :=
  graphVertexRoundDiscPotential_eq_zero G φ (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v)) p

end JainFirst.Pairwise.GraphCoefficients
