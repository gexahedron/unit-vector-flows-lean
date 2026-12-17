module

public import JainFirst.Floer.Disc
public import JainFirst.BackgroundBrane
public import Mathlib.Data.Fintype.Card

/-!
# Counts through a boundary point

The count uses the actual evaluation fibre in the marked moduli. Finiteness is
explicit both for individual classes and for the total Maslov-two evaluation fibre.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} (J : SmoothAlmostComplexStructure I M)

/-- The fibre of one-marked boundary evaluation in a fixed disc class. -/
def DiscEvaluationFiber (B : DiscClass L) (p : L) :=
  {u : DiscModuli J 1 B // DiscModuli.eval 0 u = p}

/-- Count the finite fibre in characteristic two. -/
def discEvaluationCount (B : DiscClass L) (p : L) [Finite (DiscEvaluationFiber J B p)] :
    ZMod 2 :=
  (Nat.card (DiscEvaluationFiber J B p) : ZMod 2)

/-- The disjoint union of the Maslov-two evaluation fibres through a common point. -/
def MaslovTwoEvaluationFiber (μ : DiscClass L → ℤ) (p : L) :=
  Σ B : {B : DiscClass L // μ B = 2}, DiscEvaluationFiber J B.val p

variable {k : Type} [Field k]

/-- The disc potential is the sum of the lift weights of Maslov-two discs through the
chosen point. The Maslov argument is the relative Euler pairing. -/
def discPotential
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
    (lift : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (μ : DiscClass L → ℤ) (p : L) [Finite (MaslovTwoEvaluationFiber J μ p)] : k :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ p)
  ∑ u : MaslovTwoEvaluationFiber J μ p, ↑(Additive.toMul (α := kˣ) (lift.evaluate u.1.val))

/-- If the Maslov homomorphism misses two, then the Maslov-two evaluation fibre is empty. -/
theorem isEmpty_maslovTwoEvaluationFiber (μ : DiscClass L → ℤ) (p : L)
    (hμ : ∀ B, μ B ≠ 2) : IsEmpty (MaslovTwoEvaluationFiber J μ p) :=
  ⟨fun u ↦ hμ u.1.val u.1.property⟩

/-- An empty Maslov-two evaluation fibre has zero disc potential. -/
theorem discPotential_eq_zero
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
    (lift : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (μ : DiscClass L → ℤ) (p : L) [Finite (MaslovTwoEvaluationFiber J μ p)]
    (hμ : ∀ B, μ B ≠ 2) : discPotential J lift μ p = 0 := by
  let := isEmpty_maslovTwoEvaluationFiber J μ p hμ
  simp [discPotential]

end JainFirst.Floer
