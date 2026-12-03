module

public import JainFirst.Pairwise.StageCountsCore
public import JainFirst.Pairwise.DiscreteLaurentCounts

/-!
# Complete native strip counts over discrete Laurent series

The carrier is every isolated point of the native translation quotient. Only
each integral degree fibre is finite; the full carrier need not be finite.
The series degree is the negative sum of the same inverse-circulation
exponents used in the coefficient. It is not an independently chosen grading.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise

open Floer Floer.SplitProduct

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- The field used for complete discrete-energy counts. -/
abbrev LaurentK := LaurentSeries K

/-- Native stage data with finite integral degree fibres. A geometric
construction must supply the actual labelled exponents and the two support
conditions; neither regularity nor compactification is hidden in this structure. -/
structure LaurentStageCounts (s : Finset E) where
  datum : StripData (sphereProductForm (Dart E))
  chords : Fintype (HamiltonianChord datum G.vertexConstraint (edgeStage s))
  exponent : ∀ {x y : HamiltonianChord datum G.vertexConstraint (edgeStage s)},
    IsolatedStrip x y → E → ℤ
  degree_bddBelow : ∀ x y, BddBelow (range (fun u : IsolatedStrip x y ↦ -∑ e, exponent u e))
  degree_finite : ∀ x y (n : ℤ), {u : IsolatedStrip x y | -∑ e, exponent u e = n}.Finite

namespace LaurentStageCounts

variable {G} {s : Finset E} (C : LaurentStageCounts G s)
variable {𝕜 : Type} [Field 𝕜]

abbrev Gen := HamiltonianChord C.datum G.vertexConstraint (edgeStage s)

attribute [instance] LaurentStageCounts.chords

/-- The scalar area degree is read from the existing full exponent vector. -/
def degree {x y : C.Gen} (u : IsolatedStrip x y) : ℤ := -∑ e, C.exponent u e

/-- Output rows and input columns, summing the complete native isolated carrier. -/
def matrix (f : E → 𝕜ˣ) : Matrix C.Gen C.Gen (LaurentSeries 𝕜) := fun y x ↦
  DiscreteLaurentCounts.count (C.degree (x := x) (y := y))
    (fun u ↦ (stripWeight f (C.exponent u) : 𝕜))
    (C.degree_bddBelow x y) (C.degree_finite x y)

def differential (f : E → 𝕜ˣ) :
    (C.Gen → LaurentSeries 𝕜) →ₗ[LaurentSeries 𝕜] (C.Gen → LaurentSeries 𝕜) :=
  (C.matrix f).mulVecLin

/-- Each coefficient is exactly the finite sum over that degree fibre. -/
theorem matrix_coeff (f : E → 𝕜ˣ) (x y : C.Gen) (n : ℤ) :
    (C.matrix f y x).coeff n =
      ∑ u ∈ (C.degree_finite x y n).toFinset, (stripWeight f (C.exponent u) : 𝕜) :=
  DiscreteLaurentCounts.count_coeff _ _ _ _ n

/-- A degreewise cancellation on every native fibre gives the zero complete matrix. -/
theorem matrix_zero_of_degree_sums_zero (f : E → 𝕜ˣ)
    (h : ∀ (x y : C.Gen) (n : ℤ),
      ∑ u ∈ (C.degree_finite x y n).toFinset, (stripWeight f (C.exponent u) : 𝕜) = 0) :
    C.matrix f = 0 := by
  ext y x n
  exact (C.matrix_coeff f x y n).trans (h x y n)

end LaurentStageCounts

end JainFirst.Pairwise
