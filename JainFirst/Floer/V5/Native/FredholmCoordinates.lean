module

public import JainFirst.CornerCapStripCoordinates
public import JainFirst.Floer.V5.Native.FredholmInterior

/-!
# Compact perturbations in genuine transverse-corner source coordinates

The transverse pair supplies its unitary symmetric graph coordinates by
`TransverseCornerCoordinates`, and `CornerCapStripCoordinates` extends them to the
existing completed strip source. Compactness of an interior coefficient survives
this bounded coordinate change. The source equivalence and the compact multiplier
are both constructed; neither is an input to the theorem below.

This is a constant-fibre corner construction. Curved boundary straightening and the
identification with the native global weighted chart remain separate obligations.
-/

public noncomputable section

open MeasureTheory Module TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Transversality constructs the completed source coordinates and compactness in them.
No Hamiltonian end, chosen diagonalization or previously bounded source chart is needed. -/
theorem exists_transverse_corner_compact_coefficient
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {L₀ L₁ : Submodule ℝ V}
    (h₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L₀)
    (h₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L₁)
    (hiso₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, (inner ℂ v w).im = 0)
    (hiso₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, (inner ℂ v w).im = 0)
    (htrans : Disjoint L₀ L₁)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {a : ℝ × ℝ → V →L[ℝ] V} (ha : Continuous a) (hsupport : HasCompactSupport a) :
    ∃ S : Matrix (Fin (finrank ℝ L₀)) (Fin (finrank ℝ L₀)) ℝ,
      S.IsSymm ∧ ∃ e : StripGluing.Sobolev.W1p L₀ L₁ p ≃L[ℝ]
        StripGluing.Sobolev.W1p (realSubspace (Fin (finrank ℝ L₀))) S.lagrangianChart p,
      ∃ b : Lp (V →L[ℝ] V) ∞ stripMeasure,
        b =ᵐ[stripMeasure] a ∧
          IsCompactOperator (((Lp.operatorMultiplication p b).comp
            (StripGluing.Sobolev.valueL L₀ L₁ p)).comp e.symm.toContinuousLinearMap) := by
  obtain ⟨S, hS, ⟨e⟩⟩ :=
    CornerCap.exists_transverse_corner_strip_coordinates (p := (p : ℝ≥0∞))
      h₀ h₁ hiso₀ hiso₁ htrans
  obtain ⟨b, hb, hcompact⟩ :=
    exists_compact_coefficient_of_compactSupport L₀ L₁ hp ha hsupport
  exact ⟨S, hS, e, b, hb, hcompact.comp_clm e.symm.toContinuousLinearMap⟩

end JainFirst.Floer.V5.Native
