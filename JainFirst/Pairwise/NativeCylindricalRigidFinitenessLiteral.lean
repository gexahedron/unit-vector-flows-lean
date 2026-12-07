module

public import JainFirst.Pairwise.NativeCylindricalRigidFiniteness

/-!
# Finiteness on the literal cylindrical product

The factor even-period statements supply the physical bubble cost and the
factor embeddings supply the closed Lagrangian literal supports.  This
specializes the full native rigid quotient finiteness theorem to the
paper's original lower and upper cylindrical product, without an energy
cutoff or a chosen finite subcarrier.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 JainFirst.Pairwise.GraphTrace StripCompactness
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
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
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

local instance rigidFinitenessLiteralExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {R : ℝ} (hR : 0 < R) [hRsmall : Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (D → UnitSphere)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local instance rigidFinitenessLiteralTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance rigidFinitenessLiteralTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    A r η)

variable
    (hEI : RelativeChainEnergyIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection)
    {δ : ℝ} (hReg : AllStripsRegular D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))} (v : Strip A input output), range v.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁
      (Q : N₁ → (D → UnitSphere)))
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
        (cobordismFixedBoundaryUpper hR (range Q)))
      (x₀ : ℝ × N₀) (x₁ : cylindricalTrace hR × N₁),
      cobordismFixedBoundaryLowerEmbedding hprofile P x₀ = g.val chordStart →
      cobordismFixedBoundaryUpperEmbedding hR Q x₁ = g.val chordStart →
      IsCompl (mfderiv (𝓘(ℝ).prod I₀) (Iₘ D) (cobordismFixedBoundaryLowerEmbedding hprofile P) x₀).range
        (mfderiv ((TraceModel).prod I₁) (Iₘ D) (cobordismFixedBoundaryUpperEmbedding hR Q) x₁).range)
    (hPeriodP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q))

include hEI hReg hCompact hWindow hZero hηr hClosed₀ hClosed₁ hLag₀ hLag₁ hFinite hTrans
  hPeriodP hPeriodQ

/-- **The paper's entire original rigid cylindrical quotient is finite.**
For each ordered pair of distinct complete original chords, every native
translation class with full selected index one belongs to this finite
set.  The first-bubble cost and the literal closed Lagrangian supports are
derived from the factor data.  The same family, common end rate and
positive regularity weight are retained throughout. -/
theorem indexOneQuotient_finite_literal_of_window
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))}
    (hEnds : input ≠ output) :
    (indexOneQuotient D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection input output).Finite :=
  indexOneQuotient_finite_of_window D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    selection hEI hReg hCompact hWindow
    (frozenBubbleCost_literal D hR hRsmall.out hprofile P hClosed₀ hLag₀ Q hPeriodP hPeriodQ A)
    hZero hηr
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁)
    (isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed₀)
    (isClosed_cobordismFixedBoundaryUpper_literal D hR Q hClosed₁)
    hFinite hTrans hEnds

end JainFirst.Pairwise.NativeCylindricalRigid
