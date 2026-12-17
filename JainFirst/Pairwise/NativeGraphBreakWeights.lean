module

public import JainFirst.Floer.StripBreakCutClass
public import JainFirst.Pairwise.NativeGraphStripConcatenation
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.VertexCounts

/-!
# The actual graph weights at a two-level strip break

For actual strips converging uniformly to a sewn two-level compactification,
the graph exponent is eventually the sum of the level exponents. The native
Laurent monomials therefore multiply over any commutative monoid,
without imposing a class- or weight-conservation hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V E F : Type} [Fintype E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {P : Type} {p : Filter P} {s : Finset E} {D : StripData (sphereProductForm (Dart E))}
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage s)}

variable (R : SquareNeighborhoodRetracts (Ambient E) F G.vertexConstraint (edgeStage s))
    (hV : IsCompact G.vertexConstraint) (hS : IsCompact (edgeStage s))
include R hV hS

/-- A graph-stage no-bubble two-level end with an actual uniform square
comparison gives the exact integral class sum. -/
theorem eventually_stageStripClass_eq_two_level (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (r : P → C(ChordInterval, ChordInterval))
    (hr₀ : ∀ᶠ n in p, r n 0 = 0) (hr₁ : ∀ᶠ n in p, r n 1 = 1)
    (hlim : Tendsto (fun n ↦ (w n).map.comp (squareLengthReparam (r n))) p (𝓝 (u.concatenationMap v))) :
    ∀ᶠ n in p, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  exact Strip.eventually_polygonClass_eq_two_level_of_reparam_tendsto R hV hS w u v r hr₀ hr₁ hlim

/-- The chosen graph exponent is locally additive along the actual
reparametrized compactified end. -/
theorem eventually_stageStripExponent_eq_two_level (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (r : P → C(ChordInterval, ChordInterval))
    (hr₀ : ∀ᶠ n in p, r n 0 = 0) (hr₁ : ∀ᶠ n in p, r n 1 = 1)
    (hlim : Tendsto (fun n ↦ (w n).map.comp (squareLengthReparam (r n))) p (𝓝 (u.concatenationMap v))) :
    ∀ᶠ n in p, stageStripExponent G φ (w n) = stageStripExponent G φ u + stageStripExponent G φ v := by
  filter_upwards [eventually_stageStripClass_eq_two_level G R hV hS w u v r hr₀ hr₁ hlim] with n hn
  unfold stageStripExponent
  rw [hn, map_add]

/-- The graph stage also has exact class conservation from actual translated
level and neck estimates, without taking reparametrized convergence as input. -/
theorem eventually_stageStripClass_eq_two_level_of_cut_controls (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (hctrl : ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε)) :
    ∀ᶠ n in p, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  exact Strip.eventually_polygonClass_eq_two_level_of_cut_controls R hV hS w u v hctrl

/-- Actual graph exponent addition gives multiplicativity for the associated
unit monomials over any coefficient commutative monoid (in particular the
universal coefficient ring), before field specialization. -/
theorem eventually_stageStripUnitMonomial_eq_two_level_of_cut_controls
    {K : Type} [CommMonoid K] (f : E → Kˣ) (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (hctrl : ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε)) :
    ∀ᶠ n in p, (∏ e, f e ^ stageStripExponent G φ (w n) e) =
      (∏ e, f e ^ stageStripExponent G φ u e) * (∏ e, f e ^ stageStripExponent G φ v e) := by
  filter_upwards [eventually_stageStripClass_eq_two_level_of_cut_controls G R hV hS w u v hctrl]
    with n hn
  unfold stageStripExponent
  rw [hn, map_add]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

variable {K : Type} [Field K]

/-- The native graph coefficient of an unbroken strip eventually equals the
product of the coefficients of the two literal levels. -/
theorem eventually_stageStripWeight_eq_two_level (f : E → Kˣ) (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (r : P → C(ChordInterval, ChordInterval))
    (hr₀ : ∀ᶠ n in p, r n 0 = 0) (hr₁ : ∀ᶠ n in p, r n 1 = 1)
    (hlim : Tendsto (fun n ↦ (w n).map.comp (squareLengthReparam (r n))) p (𝓝 (u.concatenationMap v))) :
    ∀ᶠ n in p, stageStripWeight G φ f (w n) = stageStripWeight G φ f u * stageStripWeight G φ f v := by
  filter_upwards [eventually_stageStripExponent_eq_two_level G φ R hV hS w u v r hr₀ hr₁ hlim] with n hn
  rw [stageStripWeight_eq_stripWeight, hn]
  simp only [stageStripWeight, stripWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Metric comparison on the two translated levels and the full intervening
neck gives exact multiplicativity of the actual graph weight at that end. -/
theorem eventually_stageStripWeight_eq_two_level_of_cut_controls
    (f : E → Kˣ) (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (hctrl : ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε)) :
    ∀ᶠ n in p, stageStripWeight G φ f (w n) = stageStripWeight G φ f u * stageStripWeight G φ f v := by
  filter_upwards [eventually_stageStripClass_eq_two_level_of_cut_controls G R hV hS w u v hctrl] with n hn
  unfold stageStripWeight stageStripExponent
  rw [hn, map_add]
  simp only [stripWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

end JainFirst.Pairwise.GraphCoefficients
