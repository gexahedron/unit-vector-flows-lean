module

public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex

/-! The selected literal cylindrical supports give the actual signed
Fredholm difference without shrinking the native uniform carrier window. -/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "Rest" D:max => (D → UnitSphere)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Target" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "PairModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₘ" D:max => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) PairModel) (sphereProductModel D))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PairModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (Rest D)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (Rest D))

local instance mixedStageCobordismRelativeSelectedUniformTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance mixedStageCobordismRelativeSelectedUniformTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {A : StripData (nativeForm D)}

/-- The selected genuine product branes and one finite transverse
literal zero-H chord carrier give an actual signed section family for
all same-ended pairs on one analytic weight window. Both determinant
sections and actual Lagrangian embeddings are constructed here. -/
theorem exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((isSymplectic_sphereAreaForm.isNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate).prod
      (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀ (P : N₀ → (Pair × (Rest D))))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (Q : N₁ → (Rest D)))
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile (range P)) (cobordismFixedBoundaryUpper hR (range Q))))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P)) (cobordismFixedBoundaryUpper hR (range Q)))
      (x₀ : ℝ × N₀) (x₁ : cylindricalTrace hR × N₁),
      cobordismFixedBoundaryLowerEmbedding hprofile P x₀ = g.val chordStart →
      cobordismFixedBoundaryUpperEmbedding hR Q x₁ = g.val chordStart →
      IsCompl (mfderiv (𝓘(ℝ).prod I₀) (Iₘ D) (cobordismFixedBoundaryLowerEmbedding hprofile P) x₀).range
        (mfderiv ((TraceModel).prod I₁) (Iₘ D) (cobordismFixedBoundaryUpperEmbedding hR Q) x₁).range) :
    let j₀ := cobordismFixedBoundaryLowerEmbedding hprofile P
    let j₁ := cobordismFixedBoundaryUpperEmbedding hR Q
    let hj₀ := cobordismFixedBoundaryLowerEmbedding_range hprofile P
    let hj₁ := cobordismFixedBoundaryUpperEmbedding_range hR Q
    ∃ C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))),
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∃ selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η,
      ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P)) (cobordismFixedBoundaryUpper hR (range Q))}
        (u v : Strip A input output),
        let hu₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : ℝ × N₀ → (Target D)) hj₀ (u.atLower s)
        let hu₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : cylindricalTrace hR × N₁ → (Target D)) hj₁ (u.atUpper s)
        let hv₀ : ∀ s, v.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : ℝ × N₀ → (Target D)) hj₀ (v.atLower s)
        let hv₁ : ∀ s, v.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : cylindricalTrace hR × N₁ → (Target D)) hj₁ (v.atUpper s)
        MixedStageCobordismRelativeUniformPairReadout D j₀ j₁ hR profile (range P) (range Q) C u v hu₀ hu₁ hv₀ hv₁
          (selection u) (selection v) := by
  intro j₀ j₁ hj₀ hj₁
  obtain ⟨C,hC₀,hC₁⟩ := exists_mixedStageCobordismRelativeNativeSections D hR hprofile P Q hClosed₀ hClosed₁ hLag₀ hLag₁
  exact ⟨C, exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc
    D j₀ j₁ hR profile (range P) (range Q) hj₀ hj₁ C hC₀ hC₁ hZero
    (mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀)
    (mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁) hFinite hTrans⟩

end JainFirst.Pairwise
