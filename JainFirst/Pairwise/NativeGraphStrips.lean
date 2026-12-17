module

public import JainFirst.Pairwise.NativeGraphBackground
public import JainFirst.Floer.Cards.PolygonMapCore
public import JainFirst.Floer.SphereProduct
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.StripPrismNativeCore

/-! Native integer exponents and Laurent weights on actual graph Floer strips.
The labels and ambient form are literally those of the pairwise graph witness.
All stages use the same integer background and the same labelled evaluation. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical TauCeti
open scoped Manifold BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open JainFirst.Floer

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The two actual stage boundaries retain their original labels in the common family. -/
def stageLabel (s : Finset E) : Bool → Option (Finset E) := Bool.rec none (some s)

theorem stageLabel_mapsTo (s : Finset E) (b : Bool) :
    Set.MapsTo (𝟙 (TopCat.of (Ambient E)))
      (stripLabels G.vertexConstraint (edgeStage s) b) (labels G (stageLabel s b)) := by
  cases b <;> exact fun _ hx ↦ hx

/-- Relabel the actual strip class into the single common graph coefficient system. -/
def stageClassMap (s : Finset E) :
    PolygonClass (TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s)) ⟶
      PolygonClass (TopCat.of (Ambient E)) (labels G) :=
  PolygonClass.map (X := TopCat.of (Ambient E)) (Y := TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s)) (labels G)
    (𝟙 (TopCat.of (Ambient E))) (stageLabel s) (stageLabel_mapsTo G s)

/-- The constructed exponent evaluation on one graph stage. -/
def stageExponent (s : Finset E) :
    PolygonClass (TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s))
      →ₗ[ℤ] (E → ℤ) :=
  (polygonExponent G φ).comp (stageClassMap G s).hom

variable {s : Finset E} {D : StripData (sphereProductForm (Dart E))}
    {input output : HamiltonianChord D G.vertexConstraint (edgeStage s)}

/-- An actual native strip determines its integer edge exponents before any circulation is chosen. -/
def stageStripExponent (u : Strip D input output) : E → ℤ :=
  stageExponent G φ s u.polygonClass

/-- Actual stationary strips have zero exponent, including nonconstant Hamiltonian chords. -/
theorem stageStripExponent_stationary (u : Strip D input output)
    (hu : SplitProduct.StationaryStrip D u) : stageStripExponent G φ u = 0 := by
  unfold stageStripExponent
  rw [stationaryStrip_polygonClass_zero u hu, map_zero]

/-- The actual geometric rectangle representative evaluated in the common graph system. -/
def stageRectangleExponent (s : Finset E) (f : C(ℝ × ℝ, Ambient E))
    (g : ∀ b, C(ℝ, stripLabels G.vertexConstraint (edgeStage s) b)) (a b : ℝ) : E → ℤ :=
  stageExponent G φ s
    (StripPrism.rectangleClass (stripLabels G.vertexConstraint (edgeStage s)) f g a b)

/-- The actual strip class agrees with its native prism rectangle. -/
theorem stageStripExponent_eq_rectangle (u : Strip D input output) :
    stageStripExponent G φ u = stageRectangleExponent G φ s u.prismMap u.prismSides 0 1 := by
  unfold stageStripExponent stageRectangleExponent
  rw [u.polygonClass_eq_rectangleClass]

/-- The integer exponents add under every literal geometric cut of a stage rectangle. -/
theorem stageRectangleExponent_cut (s : Finset E) (f : C(ℝ × ℝ, Ambient E))
    (g : ∀ b, C(ℝ, stripLabels G.vertexConstraint (edgeStage s) b))
    (hbot : ∀ r, f (r,0) = (g false r : Ambient E))
    (htop : ∀ r, f (r,1) = (g true r : Ambient E)) (a b c : ℝ) :
    stageRectangleExponent G φ s f g a c = stageRectangleExponent G φ s f g a b +
      stageRectangleExponent G φ s f g b c := by
  unfold stageRectangleExponent
  rw [StripPrism.rectangleClass_cut _ f g hbot htop a b c, map_add]

/-- Native strip exponents add over their two actual cut rectangles. -/
theorem stageStripExponent_cut (u : Strip D input output) (b : ℝ) :
    stageStripExponent G φ u = stageRectangleExponent G φ s u.prismMap u.prismSides 0 b +
      stageRectangleExponent G φ s u.prismMap u.prismSides b 1 := by
  rw [stageStripExponent_eq_rectangle]
  exact stageRectangleExponent_cut G φ s u.prismMap u.prismSides
    u.prismMap_bottom u.prismMap_top 0 b 1

variable {K : Type} [Field K]

/-- Actual native graph-strip weights are Laurent monomials by construction. -/
def stageStripWeight (f : E → Kˣ) (u : Strip D input output) : Kˣ :=
  stripWeight f (stageStripExponent G φ u)

/-- This is exactly the coefficient expression used by the existing graph witness. -/
theorem stageStripWeight_eq_stripWeight (f : E → Kˣ) (u : Strip D input output) :
    stageStripWeight G φ f u = stripWeight f (stageStripExponent G φ u) := rfl

/-- Specializing an actual stationary strip gives coefficient one. -/
theorem stageStripWeight_stationary (f : E → Kˣ) (u : Strip D input output)
    (hu : SplitProduct.StationaryStrip D u) : stageStripWeight G φ f u = 1 := by
  simp [stageStripWeight, stageStripExponent_stationary G φ u hu, stripWeight]

/-- Literal geometric cuts give the multiplicativity required of ordinary Floer weights. -/
theorem stageStripWeight_cut (f : E → Kˣ) (u : Strip D input output) (b : ℝ) :
    stageStripWeight G φ f u =
      stripWeight f (stageRectangleExponent G φ s u.prismMap u.prismSides 0 b) *
      stripWeight f (stageRectangleExponent G φ s u.prismMap u.prismSides b 1) := by
  simp only [stageStripWeight, stageStripExponent_cut G φ u b, stripWeight, Pi.add_apply,
    zpow_add, Finset.prod_mul_distrib]

end JainFirst.Pairwise.GraphCoefficients
