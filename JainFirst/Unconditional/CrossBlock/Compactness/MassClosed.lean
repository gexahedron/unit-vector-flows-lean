module

public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder

/-!
# The mass reduction with both compactness statements discharged

Package P9 (chain half) of the confined compactness plan (`research/agents/cross_block_bubbles/compactness/PLAN.md`,
section "P9"). The reductions of `Mass/Reduction.lean` and `Mass/Literal.lean` take the two compactness statements
`CylindricalLocalBubble` and `CylindricalChainExtraction` on the noncompact cylinder as hypotheses (`hBubble`,
`hChain`). Here both are discharged by the cylinder instantiations of `Cylinder.lean`
(`cylindricalLocalBubble_of_datum`/`cylindricalChainExtraction_of_datum`, and their literal forms), whose premises
are hypotheses of the accepted selection theorem.

* `exists_retained_chain_two_pi_of_window`, `profileBubbleMass_of_window`: the general datum
  (`exists_retained_chain_two_pi_of_concentrates`, `profileBubbleMass_of_compactness`). The bubble cost
  `FrozenBubbleCost` stays a premise, exactly as in `Mass/Reduction.lean` (for a general datum it is not derived).
* `exists_retained_chain_two_pi_literal_of_window`, `profileBubbleMass_literal_of_window`: the literal product
  (`exists_retained_chain_two_pi_literal`, `profileBubbleMass_literal`). Remaining premises: the energy–index identity
  `hEI`, the common compact window (`hCompact`, `hWindow`), the even factor periods of `range P` and `range Q`, and the
  hypotheses of the accepted `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc` (zero
  Hamiltonian, closed `range P` and `range Q`, Lagrangian factor maps, finitely many chords transverse at their points).

No Mass module is modified.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace StripCompactness

set_option autoImplicit false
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

local instance confinedMassClosedExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Datum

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

/-- **The retained chain and its budget for a general datum, compactness discharged.** The strong retained form
`exists_retained_chain_two_pi_of_concentrates` with `hBubble` and `hChain` proved by `cylindricalLocalBubble_of_datum`
and `cylindricalChainExtraction_of_datum`. Premises besides those of `Mass/Reduction.lean` (energy–index identity,
common compact window, bubble cost): zero Hamiltonian, Lagrangian embedded closed labels, finitely many chords
transverse at their points (hypotheses of the accepted selection theorem). -/
theorem exists_retained_chain_two_pi_of_window
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2) (hConc : Concentrates D u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy :=
  exists_retained_chain_two_pi_of_concentrates D j₀ j₁ hRange₀ hRange₁ selection hEI hCompact hWindow hCost
    (cylindricalLocalBubble_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K)
    (cylindricalChainExtraction_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans K)
    u hTwo hConc

/-- **`ProfileBubbleMass` for a general datum, compactness discharged** (`profileBubbleMass_of_compactness` with
`hBubble` and `hChain` proved; the bubble cost stays a premise as in `Mass/Reduction.lean`). -/
theorem profileBubbleMass_of_window
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) :
    ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection :=
  profileBubbleMass_of_compactness D j₀ j₁ hRange₀ hRange₁ selection hEI hCompact hWindow hCost
    (cylindricalLocalBubble_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K)
    (cylindricalChainExtraction_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans K)

end Datum

section Literal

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

local instance confinedMassClosedTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance confinedMassClosedTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    A r η)

/-- **Strong retained form on the literal product, both compactness statements discharged.** The theorem
`exists_retained_chain_two_pi_literal` (Mass/Literal.lean) with `hBubble := cylindricalLocalBubble_literal …` and
`hChain := cylindricalChainExtraction_literal …`. Premises: the energy–index identity `hEI`; the common compact
window `hCompact`, `hWindow`; the hypotheses of the accepted
`exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc` (`hZero`, `hClosed₀`, `hClosed₁`, `hLag₀`,
`hLag₁`, `hFinite`, `hTrans`, verbatim); the even factor periods `hPeriodP`, `hPeriodQ`; and the sequence (`hTwo`,
`hConc`). -/
theorem exists_retained_chain_two_pi_literal_of_window
    (hEI : RelativeChainEnergyIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection)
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
  exists_retained_chain_two_pi_literal D hR hprofile P Q selection hEI hCompact hWindow hClosed₀ hLag₀
    hPeriodP hPeriodQ
    (cylindricalLocalBubble_literal D hR hprofile P Q A hZero hClosed₀ hClosed₁ hLag₀ hLag₁ K)
    (cylindricalChainExtraction_literal D hR hprofile P Q A hZero hClosed₀ hClosed₁ hLag₀ hLag₁ hFinite hTrans K)
    u hTwo hConc

/-- **`ProfileBubbleMass` on the literal product, both compactness statements discharged.** The theorem
`profileBubbleMass_literal` (Mass/Literal.lean) with `hBubble` and `hChain` proved; premises as in
`exists_retained_chain_two_pi_literal_of_window` (without the sequence). -/
theorem profileBubbleMass_literal_of_window
    (hEI : RelativeChainEnergyIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection)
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
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q)) :
    ProfileBubbleMass D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      selection :=
  profileBubbleMass_literal D hR hprofile P Q selection hEI hCompact hWindow hClosed₀ hLag₀ hPeriodP hPeriodQ
    (cylindricalLocalBubble_literal D hR hprofile P Q A hZero hClosed₀ hClosed₁ hLag₀ hLag₁ K)
    (cylindricalChainExtraction_literal D hR hprofile P Q A hZero hClosed₀ hClosed₁ hLag₀ hLag₁ hFinite hTrans K)

end Literal

end JainFirst.Unconditional.CrossBlock.Confined
