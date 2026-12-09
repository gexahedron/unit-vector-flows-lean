module

public import JainFirst.Pairwise.NativeGraphDegrees
public import JainFirst.Pairwise.VertexCounts

/-! One coefficient system for all actual graph boundary conditions, assembled
in the integer edge lattice before specializing the circulation. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open IntegralCoefficients
local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Keep the vertex condition and every intermediate stage as distinct actual labels. -/
def labels : Option (Finset E) → Set (Ambient E)
  | none => G.vertexConstraint
  | some s => edgeStage s

abbrev labelPair (j : Option (Finset E)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Ambient E)) (labels G j)

/-- The actual native degree character at each graph boundary label. -/
def labelDegrees (j : Option (Finset E)) :
    (labelPair G j).singularHomology Zₘ 2 ⟶ ModuleCat.of ℤ (E → ℤ) :=
  match j with
  | none => vertexDegrees G φ
  | some s => stageDegrees s

include φ in
theorem labelHomologyOne_zero (j : Option (Finset E)) :
    IsZero ((labelPair G j).singularHomology Zₘ 1) := by
  cases j with
  | none => exact vertex_relativeHomologyOne_zero G φ
  | some s => exact stage_relativeHomologyOne_zero s

/-- All labels have exactly the same ambient restriction, in the integer lattice. -/
theorem labelDegrees_absolute (j : Option (Finset E)) :
    (labelPair G j).singularHomologyπ Zₘ 2 ≫ labelDegrees G φ j = ambientDegrees := by
  cases j with
  | none => exact vertexDegrees_absolute G φ
  | some s => exact stageDegrees_absolute s

/-- The common native graph background, independent of the circulation and field. -/
def background : CohomologyTwo (ModuleCat.of ℤ (E → ℤ)) (TopCat.of (Ambient E)) :=
  ambientBackground (TopCat.of (Ambient E)) (ModuleCat.of ℤ (E → ℤ))
    ambient_homologyOne_zero ambientDegrees

/-- Construct the actual relative background brane for every graph stage. -/
def branes (j : Option (Finset E)) :
    BackgroundBrane (labelPair G j) (ModuleCat.of ℤ (E → ℤ)) (background (E := E)) :=
  brane (labelPair G j) (ModuleCat.of ℤ (E → ℤ)) (labelHomologyOne_zero G φ j)
    ambient_homologyOne_zero (labelDegrees G φ j) ambientDegrees (labelDegrees_absolute G φ j)

/-- The native graph brane evaluates by the explicit degree construction. -/
theorem branes_evaluate (j : Option (Finset E))
    (c : ↥((labelPair G j).singularHomology Zₘ 2)) :
    (branes G φ j).evaluate c = labelDegrees G φ j c :=
  brane_evaluate _ _ _ _ _ _ _ c

/-- One actual labelled evaluation for vertex and all intermediate stage conditions. -/
def polygonDegrees : PolygonClass (TopCat.of (Ambient E)) (labels G) →ₗ[ℤ] (E → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of (Ambient E)) (M := ModuleCat.of ℤ (E → ℤ))
    (χ := background) (labels G) (branes G φ)

/-- Integer exponents with the manuscript's inverse-circulation convention. -/
def polygonExponent : PolygonClass (TopCat.of (Ambient E)) (labels G) →ₗ[ℤ] (E → ℤ) :=
  -polygonDegrees G φ

/-- Actual single-boundary classes retain the explicitly constructed integer degrees. -/
theorem polygonDegrees_disc (j : Option (Finset E))
    (c : ↥((labelPair G j).singularHomology Zₘ 2)) :
    polygonDegrees G φ (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) j c) = labelDegrees G φ j c := by
  rw [polygonDegrees, PolygonClass.evaluate_disc, branes_evaluate]

/-- Actual absolute classes retain the common ambient sphere degrees. -/
theorem polygonDegrees_absolute (a : IntegralSecondHomology (Ambient E)) :
    polygonDegrees G φ (PolygonClass.absolute (X := TopCat.of (Ambient E)) (labels G) a) = ambientDegrees a := by
  erw [polygonDegrees, PolygonClass.evaluate_absolute]
  exact ConcreteCategory.congr_hom
    (ambientBackground_kronecker (TopCat.of (Ambient E)) (ModuleCat.of ℤ (E → ℤ))
      ambient_homologyOne_zero ambientDegrees) a

theorem polygonExponent_disc (j : Option (Finset E))
    (c : ↥((labelPair G j).singularHomology Zₘ 2)) :
    polygonExponent G φ (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) j c) = -labelDegrees G φ j c := by
  change -polygonDegrees G φ _ = _
  rw [polygonDegrees_disc]

theorem polygonExponent_absolute (a : IntegralSecondHomology (Ambient E)) :
    polygonExponent G φ (PolygonClass.absolute (X := TopCat.of (Ambient E)) (labels G) a) = -ambientDegrees a := by
  change -polygonDegrees G φ _ = _
  rw [polygonDegrees_absolute]

variable {K : Type} [Field K]

/-- Specialize the already constructed integer exponents at any nonzero edge values. -/
def polygonWeight (f : E → Kˣ) (c : PolygonClass (TopCat.of (Ambient E)) (labels G)) : Kˣ :=
  stripWeight f (polygonExponent G φ c)

theorem polygonWeight_zero (f : E → Kˣ) : polygonWeight G φ f 0 = 1 := by
  simp [polygonWeight, stripWeight]

/-- Additivity of actual chain classes becomes multiplication of the Laurent monomials. -/
theorem polygonWeight_add (f : E → Kˣ)
    (a b : PolygonClass (TopCat.of (Ambient E)) (labels G)) :
    polygonWeight G φ f (a + b) = polygonWeight G φ f a * polygonWeight G φ f b := by
  simp [polygonWeight, stripWeight, zpow_add, Finset.prod_mul_distrib]

/-- The coefficient of every actual single-boundary class is a monomial by construction. -/
theorem polygonWeight_disc (f : E → Kˣ) (j : Option (Finset E))
    (c : ↥((labelPair G j).singularHomology Zₘ 2)) :
    polygonWeight G φ f (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) j c) =
      ∏ e, f e ^ (-labelDegrees G φ j c e) := by
  simp only [polygonWeight, polygonExponent_disc, stripWeight, Pi.neg_apply]

/-- Every sphere contribution has the common squared inverse edge weight. -/
theorem polygonWeight_absolute (f : E → Kˣ) (a : IntegralSecondHomology (Ambient E)) :
    polygonWeight G φ f (PolygonClass.absolute (X := TopCat.of (Ambient E)) (labels G) a) =
      ∏ e, f e ^ (-(2 * (dartDegree (e,false) a + dartDegree (e,true) a))) := by
  simp only [polygonWeight, polygonExponent_absolute, stripWeight, Pi.neg_apply]
  apply Finset.prod_congr rfl
  intro e _
  exact congrArg (fun n : ℤ ↦ f e ^ (-n)) (ambientDegrees_apply a e)

end JainFirst.Pairwise.GraphCoefficients
