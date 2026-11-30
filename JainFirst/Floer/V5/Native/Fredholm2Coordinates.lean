module

public import JainFirst.Floer.V5.Native.Fredholm2Weights
public import JainFirst.CornerCapStripCoordinates

/-!
# Weighted completed coordinates for a transverse Lagrangian corner

The existing transverse-corner theorem constructs the symmetric graph matrix
and bounded coordinates on the unweighted strip completion. The proved
exponential coordinate equivalences transport that construction to the actual
raw weighted completions in both directions. No weighted source equivalence
or diagonalization is an application hypothesis.

The planes here are fixed tangent planes at one corner. Varying curved boundary
frames and native global polygon source coordinates remain separate work.
-/

public noncomputable section

open Module TauCeti
open scoped ENNReal

namespace JainFirst.Floer.V5.Native

/-- Transverse Lagrangian planes construct their symmetric graph coordinates on the
completed exponentially weighted source, for every weight and admissible exponent. -/
theorem exists_transverse_corner_weighted_coordinates
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {L₀ L₁ : Submodule ℝ V}
    (h₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L₀)
    (h₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L₁)
    (hiso₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, (inner ℂ v w).im = 0)
    (hiso₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, (inner ℂ v w).im = 0)
    (htrans : Disjoint L₀ L₁) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ S : Matrix (Fin (finrank ℝ L₀)) (Fin (finrank ℝ L₀)) ℝ,
      S.IsSymm ∧ Nonempty (weightedStrip δ L₀ L₁ p ≃L[ℝ]
        weightedStrip δ (realSubspace (Fin (finrank ℝ L₀))) S.lagrangianChart p) := by
  obtain ⟨S, hS, ⟨e⟩⟩ :=
    CornerCap.exists_transverse_corner_strip_coordinates (p := p)
      h₀ h₁ hiso₀ hiso₁ htrans
  exact ⟨S, hS, ⟨((weightedStripEquiv δ L₀ L₁ p).trans e).trans
    (weightedStripEquiv δ (realSubspace (Fin (finrank ℝ L₀))) S.lagrangianChart p).symm⟩⟩

end JainFirst.Floer.V5.Native
