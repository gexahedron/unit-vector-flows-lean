module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Assembly
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Symbol
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Assembly

/-!
# Package S of the diagonal split transfer, closed: `sameFibreSplit : SameFibreSplit D`

Agent `ds3`, 5 Dec 2026. The checked assembly `sameFibreSplit_of_symbolIdentity` (S1 `Compact.exists_compactCompanion`
and S3 `sameFibre_planes_blockReduction`) applied to `ds1`'s S2 `Compact.centreSymbol_sameFibre_ae`.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]

variable {B₀ H₀ N₀ B₁ H₁ N₁ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- **Package S (`SameFibreSplit D`, frozen in `Interfaces.lean`), proved.** -/
theorem sameFibreSplit :
    SameFibreSplit D (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (N₀ := N₀) (N₁ := N₁) (N₂ := N₂) :=
  sameFibreSplit_of_symbolIdentity D (by
    intro A hA Q hQ c Z hZ hcZ hSplit σ hσ k₀ j₁ k₁ L₀ L₁ input output u x y v huv F K hFK hMK T δ planes C
      Tc δc planesc Dc
    exact Compact.centreSymbol_sameFibre_ae D hA hQ hZ hcZ hSplit u v huv F K hFK hMK T C Tc Dc)

/-- The general reference-independent form of the action follows (with the survey's proved assembly). -/
theorem splitDiagonalTransfer :
    SplitDiagonalTransfer D (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (N₀ := N₀) (N₁ := N₁) (N₂ := N₂) :=
  splitDiagonalTransfer_of_sameFibreSplit D (sameFibreSplit D)

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
