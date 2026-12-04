module

public import JainFirst.Unconditional.CrossBlock.Interface

/-!
# Energy constancy along a fixed-ended full-index-two sequence

Action `cross-block-bubbles--profile-bubble-mass`, first step. The energy–index identity
`RelativeChainEnergyIndex` (conclusion of `cross-block-bubbles--relative-chain-energy-index`), applied to the source
`u n` and the one-level chain `MatchedChain.single (u 0)`, gives `E(uₙ) - E(u₀) = π (2 - 2) = 0`. No energy bound is
supplied: the uniform bound used by the mass budget is derived here.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance crossBlockMassEnergyExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)
  {input output : HamiltonianChord A L₀ L₁}

/-- The total full index of the one-level chain of a strip is the index of that strip. -/
theorem chainIndex_single_eq (v : Strip A input output) :
    chainIndex D j₀ j₁ hRange₀ hRange₁ selection (MatchedChain.single (L₀ := L₀) (L₁ := L₁) v) =
      levelIndex D j₀ j₁ hRange₀ hRange₁ selection v := by
  change ∑ _i : Fin (0 + 1), levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = _
  simp

/-- **Energy constancy.** Every strip of a fixed-ended sequence of actual full-index-two strips has the energy of
the first strip. The only geometric input is the energy–index identity of the open action
`cross-block-bubbles--relative-chain-energy-index`, applied to the one-level chain `MatchedChain.single (u 0)`. -/
theorem energy_eq_first_of_levelIndex_two
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) (n : ℕ) :
    (u n).energy = (u 0).energy := by
  have hId := hEI (u n) (MatchedChain.single (u 0))
  rw [MatchedChain.single_energy, chainIndex_single_eq, hTwo n, hTwo 0, sub_self, Int.cast_zero,
    mul_zero] at hId
  exact sub_eq_zero.mp hId

/-- The derived uniform energy bound: no energy cutoff is supplied. -/
theorem energy_le_first_of_levelIndex_two
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) (n : ℕ) :
    (u n).energy ≤ (u 0).energy :=
  (energy_eq_first_of_levelIndex_two D j₀ j₁ hRange₀ hRange₁ selection hEI u hTwo n).le

end JainFirst.Unconditional.CrossBlock
