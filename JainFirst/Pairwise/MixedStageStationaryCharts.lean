module

public import JainFirst.Pairwise.MixedStageRoundData
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary

import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Actual normalized two-boundary charts at proper-stage chords

The chart simultaneously straightens the literal vertex support and the
inverse-flow image of the intermediate-stage support. Its center frame is
the original tangent-model identification, so its principal coefficient and
its complementary planes are the ones used by the completed operator.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Mₛ" => (D → UnitSphere)
local notation "Eₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "J₀" => potentialProductStructure D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual smooth pair supplies a normalized simultaneous local chart. -/
theorem exists_normalized_mixedStageChordChart {P : StripData σ} {s : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      P (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0))
    (g : mixedStageChord G P s) :
    ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
      (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ Eₛ),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx =
        tangentSpaceCastModel Iₛ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' edgeStage s) Q₁ := by
  have hA := range_vertexBraneParam G φ
  have hB := range_nativeStageParam s
  let g' : HamiltonianChord P (range (vertexBraneParam G φ)) (range (nativeStageParam s)) :=
    ⟨g.val, hA.symm ▸ g.property.1, hB.symm ▸ g.property.2.1, g.property.2.2⟩
  obtain ⟨χ, Q, hx, hzero, _, _, _, h₀, h₁, _⟩ :=
    exists_chordFlow_endDarbouxChart P hσ hnd g'
  obtain ⟨ψ, hx', U, _, hψ₀, hframe, hplanes⟩ :=
    exists_normalized_partialChart χ hx hzero (tangentSpaceCastModel Iₛ (g.val chordStart))
  refine ⟨ψ, hx', (boundaryPlane _).map U.toLinearMap, Q.map U.toLinearMap,
    hψ₀, hframe, ?_, ?_⟩
  · rw [← hA]
    exact hplanes _ _ h₀
  · rw [← hB]
    exact hplanes _ _ h₁

/-- The round complex structure in the normalized chart's original model. -/
def mixedStageStationaryStructure {P : StripData σ} {s : Finset E}
    (g : mixedStageChord G P s) : AlmostComplexStructure Eₛ :=
  ((J₀).almostComplexStructureAt (g.val chordStart)).transport
    (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv

omit [DecidableEq E] in
private theorem mixedStage_partialChartFrame_eq_of_eq
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞) {x y : Mₛ}
    (hx : x ∈ ψ.source) (hy : y ∈ ψ.source) (h : x = y) :
    (partialChartFrame ψ x hx : Eₛ ≃L[ℝ] Eₛ) = partialChartFrame ψ y hy := by
  subst y
  rfl

/-- Both normalized boundary planes are actual complementary Lagrangians. -/
theorem mixedStage_normalizedChart_complementaryLagrangians {P : StripData σ} {s : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      P (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0))
    (g : mixedStageChord G P s) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart))
    {Q₀ Q₁ : Submodule ℝ Eₛ}
    (hQ₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀)
    (hQ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' edgeStage s) Q₁) :
    let Ω := ((hσ).isNondegenerate.symplecticFormAt (g.val chordStart)).transport
      (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv
    IsCompl Q₀ Q₁ ∧ Ω.IsLagrangian Q₀ ∧ Ω.IsLagrangian Q₁ ∧
      Ω.Compatible (mixedStageStationaryStructure G g) := by
  let c := Classical.choice (nonempty_mixedStageChordCorner G φ g)
  let j₁ := chordFlow P 1 0 ∘ nativeStageParam s
  have hA := range_vertexBraneParam G φ
  have hB := range_nativeStageParam s
  have hB' : range j₁ = chordFlow P 0 1 ⁻¹' edgeStage s := by
    rw [chordFlowReverse_range P hσ, hB]
  have hP₀ : ψ.toOpenPartialHomeomorph.IsImage (range (vertexBraneParam G φ)) Q₀ := hA.symm ▸ hQ₀
  have hP₁ : ψ.toOpenPartialHomeomorph.IsImage (range j₁) Q₁ := hB'.symm ▸ hQ₁
  have hab : chordFlow P 0 1 (vertexBraneParam G φ c.lower) = nativeStageParam s c.upper := by
    rw [c.atLower, c.atUpper]
    exact chord_eq_flow P (hσ).isNondegenerate g chordFinish
  have hab' : vertexBraneParam G φ c.lower = j₁ c.upper := by
    change vertexBraneParam G φ c.lower = chordFlow P 1 0 (nativeStageParam s c.upper)
    rw [← hab, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self]
  have hxc : vertexBraneParam G φ c.lower ∈ ψ.source := c.atLower ▸ hx
  have h := adaptedChart_complementary_lagrangian_planes (hσ).isNondegenerate hnd.1
    (chordFlowReverse_lagrangianEmbedding P hσ hnd.2.1 1) hab'
    (chordFlowReverse_tangent_isCompl P hσ hnd c.lower c.upper hab) ψ hxc hP₀ hP₁
  dsimp only at h
  have hFrame : (partialChartFrame ψ (vertexBraneParam G φ c.lower) hxc : Eₛ ≃L[ℝ] Eₛ) =
      tangentSpaceCastModel Iₛ (g.val chordStart) :=
    (mixedStage_partialChartFrame_eq_of_eq ψ hxc hx c.atLower).trans hF
  rw [hFrame] at h
  let S (y : Mₛ) : SymplecticForm Eₛ := (hσ).isNondegenerate.symplecticFormAt y
  have hs : S (vertexBraneParam G φ c.lower) = S (g.val chordStart) := congrArg S c.atLower
  change ((hσ).isNondegenerate.symplecticFormAt (vertexBraneParam G φ c.lower) : SymplecticForm Eₛ) =
    (hσ).isNondegenerate.symplecticFormAt (g.val chordStart) at hs
  rw [hs] at h
  exact ⟨h.1, h.2.1, h.2.2,
    ((productStructure_compatible D).compatibleAt (g.val chordStart)).transport
      (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv⟩

omit [DecidableEq E] [Fintype V] in
/-- The chart's zero coefficient is exactly the original round model. -/
theorem mixedStage_normalizedChart_structure_zero {P : StripData σ} {s : Finset E}
    (g : mixedStageChord G P s) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (hx : g.val chordStart ∈ ψ.source) (h0 : ψ (g.val chordStart) = 0)
    (hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart)) :
    (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 =
      (mixedStageStationaryStructure G g).toLinearMap.toContinuousLinearMap := by
  rw [partialChartStructure_center_of_frame _ ψ hx h0 _ hF]
  apply ContinuousLinearMap.ext
  intro v
  let x := g.val chordStart
  let e := tangentSpaceCastModel Iₛ x
  change e ((J₀).toEndomorphism x (e.symm v)) = (mixedStageStationaryStructure G g) v
  rw [mixedStageStationaryStructure, AlmostComplexStructure.transport_apply]
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  rfl

/-- The actual normalized completed operator has a positive interval of inverse weights. -/
theorem exists_mixedStageChart_smallWeight_principal_isInvertible
    {P : StripData σ} {s : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      P (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow P 0))
    (g : mixedStageChord G P s) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart))
    {Q₀ Q₁ : Submodule ℝ Eₛ}
    (hQ₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀)
    (hQ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' edgeStage s) Q₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripConstantPrincipal (mixedStageStationaryStructure G g).toLinearMap.toContinuousLinearMap
        δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  obtain ⟨hcomp, hL₀, hL₁, hJ⟩ :=
    mixedStage_normalizedChart_complementaryLagrangians G φ hnd g ψ hx hF hQ₀ hQ₁
  exact exists_smallWeight_stripConstantPrincipal_isInvertible hJ hL₀ hL₁ hcomp.disjoint

end JainFirst.Pairwise
