module

public import JainFirst.Floer.StripClassConcatenation
public import JainFirst.Pairwise.NativeGraphStrips

/-!
# Graph coefficients on genuinely sewn Hamiltonian strips

The full matching Hamiltonian chord is retained by the native concatenation.
The weight of its actual sewn square is the product of the original weights.
No analytic compactification is constructed here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped Manifold BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open JainFirst.Floer

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {s : Finset E} {D : StripData (sphereProductForm (Dart E))}
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage s)}

/-- The common graph evaluation adds on the actual map sewn along a whole Hamiltonian chord. -/
theorem stageStripExponent_concatenation (u : Strip D middle output)
    (v : Strip D input middle) :
    stageExponent G φ s (u.concatenationClass v) =
      stageStripExponent G φ u + stageStripExponent G φ v := by
  change stageExponent G φ s (u.concatenationClass v) =
    stageExponent G φ s u.polygonClass + stageExponent G φ s v.polygonClass
  rw [Strip.concatenationClass_eq_add, map_add]

variable {K : Type} [Field K]

/-- The coefficient of the genuine sewn map is exactly the product of its two strip weights. -/
theorem stageStripWeight_concatenation (f : E → Kˣ)
    (u : Strip D middle output) (v : Strip D input middle) :
    stripWeight f (stageExponent G φ s (u.concatenationClass v)) =
      stageStripWeight G φ f u * stageStripWeight G φ f v := by
  rw [stageStripExponent_concatenation G φ u v]
  simp only [stageStripWeight, stripWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

end JainFirst.Pairwise.GraphCoefficients
