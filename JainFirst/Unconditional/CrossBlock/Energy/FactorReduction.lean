module

public import JainFirst.Unconditional.CrossBlock.Energy.UpperFactor

/-!
# From monotonicity of the two factor branes to the energy–index identity

On the literal product the two labels are `Γ × range P` and `T × range Q`. The lower label is handled by
`pairDiscMonotone_lower` (the planar graph factor contributes nothing), the upper label by
`pairDiscMonotone_upper_of_generation` (trace slices carry the proved trace monotonicity, remaining-factor slices the
monotonicity of `range Q`). Together they give `PairDiscMonotone` (`pairDiscMonotone_of_factors`), hence the action's
conclusion (`relativeChainEnergyIndex_of_factors`).

Hypotheses beyond those of the accepted fixed-cylinder theorems: `LowerFactorMaslovArea` for `range P`,
`RestFactorMaslovArea` for `range Q` (both `FactorMaslovArea`, to be supplied by the stage Maslov calibrations, the
compact-stage area and the brane attachment), and `UpperSliceGeneration` for the pair `(Xₘ, T × range Q)` (topology
only; not proved).
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Rest" => (D → UnitSphere)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Iₖ" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

local instance factorReductionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Bₚ Hₚ Nₚ : Type} [NormedAddCommGroup Bₚ] [NormedSpace ℝ Bₚ] [FiniteDimensional ℝ Bₚ]
  [TopologicalSpace Hₚ] {Iₚ : ModelWithCorners ℝ Bₚ Hₚ} [Iₚ.Boundaryless]
  [TopologicalSpace Nₚ] [ChartedSpace Hₚ Nₚ] [IsManifold Iₚ ∞ Nₚ]
  {Bq Hq Nq : Type} [NormedAddCommGroup Bq] [NormedSpace ℝ Bq] [FiniteDimensional ℝ Bq]
  [TopologicalSpace Hq] {Iq : ModelWithCorners ℝ Bq Hq} [Iq.Boundaryless]
  [TopologicalSpace Nq] [ChartedSpace Hq Nq] [IsManifold Iq ∞ Nq]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- **`PairDiscMonotone` from the two factor branes.** On the literal product with factor branes `range P` and
`range Q`, monotonicity of the two factors (`FactorMaslovArea`) and slice generation of the upper label give
monotonicity of the pair, label by label, for sections `C` carrying the tangent planes. -/
theorem pairDiscMonotone_of_factors {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest)) (hClosedP : IsClosed (range P))
    (hLagP : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap Iₚ
      (P : Nₚ → Pair × Rest))
    (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest) (hClosedQ : IsClosed (range Q))
    (hLagQ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower profile (range P))
    (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q))
    (C : MixedStageCobordismRelativeSections D
      (stripLabels (cobordismFixedBoundaryLower profile (range P)) (cobordismFixedBoundaryUpper hR (range Q))))
    (hC₀ : ∀ x (hx : j₀ x ∈ cobordismFixedBoundaryLower profile (range P)),
      C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR (range Q)),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hP : LowerFactorMaslovArea D P hLagP) (hQ : RestFactorMaslovArea D Q hLagQ)
    (hGen : UpperSliceGeneration D hR (range Q)) :
    PairDiscMonotone D j₀ j₁ hj₀ hj₁ C hL₀ hL₁ := by
  have : Fact (R < 1 / 8) := ⟨hsmall⟩
  intro b B
  cases b
  · exact pairDiscMonotone_lower D j₀ j₁ hprofile P hClosedP hLagP hj₀ hj₁ C hC₀ hL₀ hL₁ hP B
  · exact pairDiscMonotone_upper_of_generation D hR j₀ j₁ Q hClosedQ hLagQ hQ hGen hj₀ hj₁ C hC₁ hL₀ hL₁ B

/-- **The energy–index identity of matched chains from the two factor branes.** Under the hypotheses of the accepted
fixed-cylinder theorems (zero Hamiltonian, Lagrangian embeddings, transverse chords, `R < 1/8`, closed Lagrangian
factor branes), monotonicity of the two factor branes and slice generation of the upper label, every selection
satisfies `RelativeChainEnergyIndex`. -/
theorem relativeChainEnergyIndex_of_factors {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding Iₚ Iₖ ∞ Nₚ (Pair × Rest)) (hClosedP : IsClosed (range P))
    (hLagP : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap Iₚ
      (P : Nₚ → Pair × Rest))
    (Q : SmoothEmbedding Iq (sphereProductModel D) ∞ Nq Rest) (hClosedQ : IsClosed (range Q))
    (hLagQ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap Iq (Q : Nq → Rest))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower profile (range P))
    (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range Q))
    (C : MixedStageCobordismRelativeSections D
      (stripLabels (cobordismFixedBoundaryLower profile (range P)) (cobordismFixedBoundaryUpper hR (range Q))))
    (hC₀ : ∀ x (hx : j₀ x ∈ cobordismFixedBoundaryLower profile (range P)),
      C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR (range Q)),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    {A : StripData (nativeForm D)} (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
        (cobordismFixedBoundaryUpper hR (range Q))) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (hP : LowerFactorMaslovArea D P hLagP) (hQ : RestFactorMaslovArea D Q hLagQ)
    (hGen : UpperSliceGeneration D hR (range Q))
    {r η : ℝ} (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η) :
    RelativeChainEnergyIndex D j₀ j₁ hj₀ hj₁ selection :=
  relativeChainEnergyIndex_of_pairDiscMonotone D j₀ j₁ hR profile (range P) (range Q) hj₀ hj₁ C hC₀ hC₁
    hZero hL₀ hL₁ hTrans
    (pairDiscMonotone_of_factors D j₀ j₁ hR hsmall hprofile P hClosedP hLagP Q hClosedQ hLagQ hj₀ hj₁ C hC₀ hC₁
      hL₀ hL₁ hP hQ hGen) selection

end JainFirst.Unconditional.CrossBlock
