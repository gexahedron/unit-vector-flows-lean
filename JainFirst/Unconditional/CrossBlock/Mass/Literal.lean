module

public import JainFirst.Unconditional.CrossBlock.Mass.Reduction
public import JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere

/-!
# The profile-and-bubble mass budget on the literal cylindrical product

Action `cross-block-bubbles--profile-bubble-mass`, assembled for the literal product supports
`j₀ = cobordismFixedBoundaryLowerEmbedding hprofile P` and `j₁ = cobordismFixedBoundaryUpperEmbedding hR Q`
(the form of `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc`).

* `frozenBubbleCost_literal`: the bubble cost (`FrozenBubbleCost`) is **derived**: spheres cost at least `4π` for
  every tame structure (`four_pi_le_sphere_area`), discs on the lower and upper labels at least `2π`
  (`lowerLabel_two_pi_le_disc_area`, `upperLabel_two_pi_le_disc_area`), from the monotonicity of the two factor
  branes `range P`, `range Q` (`FactorEvenPeriods`), the proved trace monotonicity and positivity of area.
* `exists_retained_chain_two_pi_literal` (strong retained form) and `profileBubbleMass_literal`: the action's
  conclusion, from the energy–index identity, the common compact window, the factor monotonicity and the two
  compactness statements `CylindricalLocalBubble`, `CylindricalChainExtraction`, which have no source on the
  noncompact cylinder. **These two hypotheses are not conclusions of needs of the action; the action is not closed.**
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CrossBlock

open Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

local instance crossBlockMassLiteralExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **The bubble cost on the literal product, derived from factor monotonicity.** -/
theorem frozenBubbleCost_literal {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I₀ ((PModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (D → UnitSphere)))
    (hClosed₀ : IsClosed (range P))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    (hPeriodP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q))
    (A : StripData (nativeForm D)) :
    FrozenBubbleCost D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) := by
  refine ⟨fun t s hs ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have h := four_pi_le_sphere_area D hprofile P hClosed₀ hLag₀ (A.freezeSmooth_tames t) s hs
    linarith [Real.pi_pos]
  · exact lowerLabel_two_pi_le_disc_area D hprofile P hClosed₀ hLag₀ hPeriodP (A.freezeSmooth_tames 0) d hd
  · exact upperLabel_two_pi_le_disc_area D hR hsmall hPeriodQ (A.freezeSmooth_tames 1) d hd

variable {R : ℝ} (hR : 0 < R) [hRsmall : Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (D → UnitSphere)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local instance crossBlockMassLiteralTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance crossBlockMassLiteralTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    A r η)

/-- **Strong retained form on the literal product (conditional on the two compactness statements).** -/
theorem exists_retained_chain_two_pi_literal
    (hEI : RelativeChainEnergyIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))} (v : Strip A input output), range v.map ⊆ K)
    (hClosed₀ : IsClosed (range P))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hPeriodP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q))
    (hBubble : CylindricalLocalBubble D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K)
    (hChain : CylindricalChainExtraction D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection (u n) = 2)
    (hConc : Concentrates D u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy :=
  exists_retained_chain_two_pi_of_concentrates D _ _ _ _ selection hEI hCompact hWindow
    (frozenBubbleCost_literal D hR hRsmall.out hprofile P hClosed₀ hLag₀ Q hPeriodP hPeriodQ A)
    hBubble hChain u hTwo hConc

/-- **`ProfileBubbleMass` on the literal product (conditional on the two compactness statements).** -/
theorem profileBubbleMass_literal
    (hEI : RelativeChainEnergyIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))} (v : Strip A input output), range v.map ⊆ K)
    (hClosed₀ : IsClosed (range P))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hPeriodP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q))
    (hBubble : CylindricalLocalBubble D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K)
    (hChain : CylindricalChainExtraction D A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q)) K) :
    ProfileBubbleMass D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection :=
  profileBubbleMass_of_compactness D _ _ _ _ selection hEI hCompact hWindow
    (frozenBubbleCost_literal D hR hRsmall.out hprofile P hClosed₀ hLag₀ Q hPeriodP hPeriodQ A) hBubble hChain

end JainFirst.Unconditional.CrossBlock
