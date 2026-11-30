module

public import JainFirst.NativeInterface.V2.BlockPolygonSobolev
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyCoherence
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-! The original harmonic ends and source norm for every selected seed parameter. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A E H M O : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ, A).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v)) (a : A)

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedParameterGeometry η hη (blockFloerGeometry P J hJ degree) a

/-- The actual all-arity seed parameter leaves every prescribed strip pair
and pulled-back end equation in place. -/
theorem blockSeedParameterGeometry_matchesEnds : (D).MatchesEnds :=
  blockSeedFamilyFloerGeometry_matchesEnds P J hJ degree
    (fun r ↦ η r a) (blockSeedFamilyParameter_smooth η hη a)

variable {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n) (hn : 2 ≤ n) (δ : ℝ)

/-- The same original weighted source norm is cylindrical on the selected
parameter's literal end charts, with both signed ends included. -/
theorem blockSeedParameterGeometry_harmonicSobolev :
    (harmonicPolygonSobolevData d hn δ).Valid d ∧
      CylindricalOnEnds ((D).polygonData n X d) (harmonicPolygonSobolevData d hn δ) δ := by
  obtain ⟨hS, hC⟩ := blockFloerGeometry_harmonicSobolev P J hJ degree X d hn δ
  refine ⟨hS, ?_⟩
  intro i q hq
  simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart] using hC i q hq

/-- Every selected end is the actual harmonic affine end on its full closed
half-strip. This is the chart identity needed by the native background construction. -/
theorem blockSeedParameterGeometry_harmonicChart (i : Fin (n + 1)) :
    EqOn (((D).polygonData n X d).endChart i).toFun
      ((harmonicAffineEndRadii d hn).chart i).toFun (endHalfStrip (decide (i = 0))) := by
  intro q hq
  rw [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  exact blockFloerGeometry_chart d hn P X J hJ degree i hq.2

end JainFirst.NativeInterface.V2
