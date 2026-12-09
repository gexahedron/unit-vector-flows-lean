module

public import JainFirst.Pairwise.NativeCylindricalRigidProfiles

/-!
# Index-one profiles on the literal cylindrical product

The factor even-period statements derive the physical first-bubble cost.
The literal embeddings derive closed Lagrangian lower and upper supports.
Thus the single-profile theorem for the paper's cylinder has neither a
compactness-interface nor a bubble-cost premise.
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

local instance rigidProfilesLiteralExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance rigidProfilesLiteralTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance rigidProfilesLiteralTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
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
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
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

local notation "m[" u "]" => levelIndex D
  (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
  (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
  selection u

include hEI hReg hCompact hWindow hZero hClosed₀ hClosed₁ hLag₀ hLag₁ hFinite hTrans hPeriodP hPeriodQ

/-- The literal lower and upper cylindrical product supports have no
index-one concentration.  The `2π` first-bubble cost is derived from the
two factor even-period statements and trace geometry. -/
theorem not_concentrates_index_one_literal_of_window
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))}
    (u : ℕ → Strip A input output) (hIndex : ∀ n, m[u n] = 1) :
    ¬ Concentrates D u :=
  not_concentrates_of_constant_index_lt_two D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    selection hEI hReg hCompact hWindow
    (frozenBubbleCost_literal D hR hRsmall.out hprofile P hClosed₀ hLag₀ Q hPeriodP hPeriodQ A)
    (cylindricalLocalBubble_literal D hR hprofile P Q A hZero hClosed₀ hClosed₁ hLag₀ hLag₁ K)
    (cylindricalChainExtraction_literal D hR hprofile P Q A hZero hClosed₀ hClosed₁ hLag₀ hLag₁
      hFinite hTrans K) u hIndex (by norm_num)

/-- The complete single-profile result on the paper's literal cylindrical
product.  Every auxiliary local-bubble, matched-chain and bubble-cost
input is discharged from the same original datum and factor supports. -/
theorem exists_single_selected_profile_index_one_literal_of_window
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))}
    (hEnds : input ≠ output) (u : ℕ → Strip A input output) (hIndex : ∀ n, m[u n] = 1) :
    ∃ (χ : ℝ), 0 < χ ∧ ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧
      ∃ p : ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D)
        (u ∘ σ) c χ,
        p.concentration = ∅ ∧ p.strip.Nonstationary ∧
        p.input = input ∧ p.output = output ∧
        p.strip.energy = (u 0).energy ∧ m[p.strip] = 1 ∧
        ∀ ε > (0 : ℝ), ∃ S > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          S ≤ |s - c n| → (u (σ n)).longitudinalWindowMass s 2 < ε :=
  exists_single_selected_profile_index_one_of_window D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    selection hEI hReg hCompact hWindow
    (frozenBubbleCost_literal D hR hRsmall.out hprofile P hClosed₀ hLag₀ Q hPeriodP hPeriodQ A)
    hZero
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁)
    (isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed₀)
    (isClosed_cobordismFixedBoundaryUpper_literal D hR Q hClosed₁)
    hFinite hTrans hEnds u hIndex

end JainFirst.Pairwise.NativeCylindricalRigid
