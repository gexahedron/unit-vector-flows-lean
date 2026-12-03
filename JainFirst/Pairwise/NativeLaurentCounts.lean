module

public import JainFirst.Pairwise.LaurentStageCounts
public import JainFirst.Pairwise.NativeGraphModuli
public import JainFirst.Pairwise.NativeGraphBreakWeights
public import JainFirst.Floer.StripOrbitEnergy
public import JainFirst.StripCompactnessEnergy

/-!
# Discrete Laurent counts of the actual graph strip classes

The degree is the negative sum of the actual inverse-circulation exponents.
It descends on the complete native quotient and is additive at actual two-level
breaks. Energy-bounded finiteness and an affine degree bound suffice to construct
the complete stage counts. The geometric area/degree estimate remains an explicit
input; it is not replaced by a Fredholm-index assumption.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti
open scoped BigOperators Classical ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Sum the positive degree vector in the common labelled coefficient system. -/
def polygonTotalDegree : PolygonClass (TopCat.of (Ambient E)) (labels G) →ₗ[ℤ] ℤ :=
  (∑ e : E, (LinearMap.proj e : (E → ℤ) →ₗ[ℤ] ℤ)).comp (polygonDegrees G φ)

@[simp] theorem polygonTotalDegree_apply
    (a : PolygonClass (TopCat.of (Ambient E)) (labels G)) :
    polygonTotalDegree G φ a = ∑ e, polygonDegrees G φ a e := by
  simp [polygonTotalDegree]

/-- It is the negative total of the manuscript's inverse-circulation exponent. -/
theorem polygonTotalDegree_eq_neg_exponent_sum
    (a : PolygonClass (TopCat.of (Ambient E)) (labels G)) :
    polygonTotalDegree G φ a = -∑ e, polygonExponent G φ a e := by
  simp [polygonExponent]

variable {s : Finset E} {D : StripData (sphereProductForm (Dart E))}
    {input output : HamiltonianChord D G.vertexConstraint (edgeStage s)}

/-- The complete native isolated orbit carries its actual total integer degree. -/
def stageIsolatedTotalDegree (q : IsolatedStrip input output) : ℤ :=
  -∑ e, stageIsolatedExponent G φ q e

theorem stageIsolatedTotalDegree_eq_polygon (q : IsolatedStrip input output) :
    stageIsolatedTotalDegree G φ q =
      polygonTotalDegree G φ (stageClassMap G s q.val.polygonClass) := by
  rw [polygonTotalDegree_eq_neg_exponent_sum]
  rfl

/-- A canonical complete native count with its actual geometric exponents. -/
def canonicalLaurentStageCounts (s : Finset E)
    (D : StripData (sphereProductForm (Dart E)))
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (hbelow : ∀ (x y : HamiltonianChord D G.vertexConstraint (edgeStage s)),
      BddBelow (range (stageIsolatedTotalDegree G φ (input := x) (output := y))))
    (hfinite : ∀ (x y : HamiltonianChord D G.vertexConstraint (edgeStage s)) (n : ℤ),
      {u : IsolatedStrip x y | stageIsolatedTotalDegree G φ u = n}.Finite) :
    LaurentStageCounts G s where
  datum := D
  chords := chords
  exponent := stageIsolatedExponent G φ
  degree_bddBelow := hbelow
  degree_finite := hfinite

@[simp] theorem canonicalLaurentStageCounts_exponent
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (hbelow : ∀ (x y : HamiltonianChord D G.vertexConstraint (edgeStage s)),
      BddBelow (range (stageIsolatedTotalDegree G φ (input := x) (output := y))))
    (hfinite : ∀ (x y : HamiltonianChord D G.vertexConstraint (edgeStage s)) (n : ℤ),
      {u : IsolatedStrip x y | stageIsolatedTotalDegree G φ u = n}.Finite)
    (u : IsolatedStrip input output) :
    (canonicalLaurentStageCounts G φ s D chords hbelow hfinite).exponent u =
      stageExponent G φ s u.val.polygonClass := rfl

/-- The actual nonnegative quotient energy supplies the lower support bound;
energy-bounded finiteness supplies each degree fibre. -/
theorem stageIsolatedTotalDegree_support
    (hfinite : ∀ B : ℝ, {u : IsolatedStrip input output | u.val.energy ≤ B}.Finite)
    (C : ℝ) (hbound : ∀ u : IsolatedStrip input output,
      u.val.energy ≤ (2 * Real.pi) * (stageIsolatedTotalDegree G φ u : ℝ) + C) :
    BddBelow (range (stageIsolatedTotalDegree G φ (input := input) (output := output))) ∧
      ∀ n : ℤ, {u : IsolatedStrip input output | stageIsolatedTotalDegree G φ u = n}.Finite := by
  apply DiscreteLaurentCounts.degree_support_of_energy _ (fun u ↦ u.val.energy)
    (2 * Real.pi) C (by positivity) _ hbound hfinite
  intro u
  obtain ⟨q, hq⟩ := Quotient.exists_rep u.val
  rw [← hq, StripModuli.energy_mk]
  exact q.val.energy_nonneg

/-- Construct the completed stage from actual energy bounds, without total
finiteness or a relative integer Fredholm-index formula. -/
def canonicalLaurentStageCounts_of_energy (s : Finset E)
    (D : StripData (sphereProductForm (Dart E)))
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (hfinite : ∀ (x y : HamiltonianChord D G.vertexConstraint (edgeStage s)) (B : ℝ),
      {u : IsolatedStrip x y | u.val.energy ≤ B}.Finite)
    (hbound : ∀ (x y : HamiltonianChord D G.vertexConstraint (edgeStage s)),
      ∃ C : ℝ, ∀ u : IsolatedStrip x y,
        u.val.energy ≤ (2 * Real.pi) * (stageIsolatedTotalDegree G φ u : ℝ) + C) :
    LaurentStageCounts G s := by
  choose C hC using hbound
  exact canonicalLaurentStageCounts G φ s D chords
    (fun x y ↦ (stageIsolatedTotalDegree_support G φ (hfinite x y) (C x y) (hC x y)).1)
    (fun x y ↦ (stageIsolatedTotalDegree_support G φ (hfinite x y) (C x y) (hC x y)).2)

section Breaking

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Type} {p : Filter P} {middle : HamiltonianChord D G.vertexConstraint (edgeStage s)}
    (R : SquareNeighborhoodRetracts (Ambient E) F G.vertexConstraint (edgeStage s))
    (hV : IsCompact G.vertexConstraint) (hS : IsCompact (edgeStage s))

include R hV hS

/-- At an actual two-level break, the Laurent exponents add with no index premise. -/
theorem eventually_stageStripTotalDegree_eq_two_level_of_cut_controls
    (w : P → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (hctrl : ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε)) :
    ∀ᶠ n in p, (-∑ e, stageStripExponent G φ (w n) e) =
      (-∑ e, stageStripExponent G φ u e) + (-∑ e, stageStripExponent G φ v e) := by
  filter_upwards [eventually_stageStripClass_eq_two_level_of_cut_controls
    G R hV hS w u v hctrl] with n hn
  unfold stageStripExponent
  rw [hn, map_add]
  simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]

end Breaking

end JainFirst.Pairwise.GraphCoefficients
