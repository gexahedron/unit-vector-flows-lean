module

public import JainFirst.Pairwise.MixedStageRelativeActualRoundModelIndex
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Pairwise.MixedStageSpatialFredholm
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# The proper-stage signed integer on the selected actual weighted sections

The common signed comparison of the actual measured traces is transported
through the original nonlinear chart derivatives. It equals the sum of
the two actual ordinary disc contributions, not just a parity.
-/

public noncomputable section

open CategoryTheory Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000
set_option synthInstance.maxHeartbeats 190000

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hfGeom" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "A" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (A axes) stage
local notation "L" => graphBranes G φ Floer.V2.Label.vertex
local notation "midEnd" d:max => (mixedStageRelativeEdge d, stripTransportMidpoint)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "D'" axes:max u:max T:max δ:max =>
  (stripConstantPrincipal
    (LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap (mixedStageSpatialReferenceComplex G axes u)))
    δ (mixedStageSpatialPlanes G φ axes u T) 4)

local instance mixedStageRelativeActualRoundExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open scoped Matrix.Norms.Operator

/-- The full integer and the two actual ordinary disc contributions belong
to the original nonlinear weighted derivatives, on one selected genuine
round height datum and one common interval of positive weights. -/
theorem exists_mixedStageRelative_actualRoundSectionIndex_eq_disc [Nonempty Dt] :
    ∃ axes : Dt → Vec3, ∃ ε > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage)
      (u v : Strip (A axes) i o) (δ : ℝ), 0 < δ → δ < ε →
        ∃ (c d : StripSectionChart (A axes) i o 4 δ),
          c.SectionRealized (A axes) i o L (nativeStageBrane stage) ∧
          d.SectionRealized (A axes) i o L (nativeStageBrane stage) ∧
          0 ∈ c.core ∧ 0 ∈ d.core ∧ c.map 0 = u.map ∧ d.map 0 = v.map ∧
          c.sectionMap 0 = 0 ∧ d.sectionMap 0 = 0 ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧ (fderiv ℝ d.sectionMap 0).IsFredholm ∧
          (fderiv ℝ c.sectionMap 0).index - (fderiv ℝ d.sectionMap 0).index =
            mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) ∧
          ∃ (a : DiscClass (M := Dt → UnitSphere) G.vertexConstraint)
            (b : DiscClass (M := Dt → UnitSphere) (edgeStage stage)),
            u.polygonClass - v.polygonClass =
              PolygonClass.disc (X := TopCat.of (Dt → UnitSphere)) (stripLabels G.vertexConstraint (edgeStage stage)) false a +
              PolygonClass.disc (X := TopCat.of (Dt → UnitSphere)) (stripLabels G.vertexConstraint (edgeStage stage)) true b ∧
            (fderiv ℝ c.sectionMap 0).index - (fderiv ℝ d.sectionMap 0).index =
              mixedStageDiscMaslov G φ none a + mixedStageDiscMaslov G φ (some stage) b := by
  obtain ⟨axes, hnd, hfinite⟩ := exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData Dt)
  obtain ⟨ε₀, hε₀, hCharts⟩ := exists_mixedStage_fredholm_spatialSectionCharts_of_nondegenerate G φ axes hnd hfinite
  obtain ⟨ε₁, hε₁, hRelative⟩ := exists_mixedStageRelative_actualRoundModelIndex_eq_native G φ axes hnd hfinite
  refine ⟨axes, min ε₀ ε₁, lt_min hε₀ hε₁, fun stage i o u v δ hδ hδε ↦ ?_⟩
  have hδ₀ := hδε.trans_le (min_le_left ε₀ ε₁)
  have hδ₁ := hδε.trans_le (min_le_right ε₀ ε₁)
  obtain ⟨T, hT, bg₀, _, S₀, U₀, hU₀, hG₀, hF₀, _, _, hMap₀, hReal₀, hFD₀, hFred₀, hIndex₀, hRound₀⟩ :=
    hCharts stage i o u δ hδ hδ₀
  obtain ⟨S, hS, bg₁, _, S₁, U₁, hU₁, hG₁, hF₁, _, _, hMap₁, hReal₁, hFD₁, hFred₁, hIndex₁, hRound₁⟩ :=
    hCharts stage i o v δ hδ hδ₀
  let g (w : Strip (A axes) i o) := mixedStageSpatialPrincipal G φ axes w (A axes).complexStructure
  let f (w : Strip (A axes) i o) := mixedStageSpatialZerothResidual G φ axes w (A axes).complexStructure
  let c := S₀.spatialSectionChart bg₀ U₀ hU₀ (g u) (f u) hG₀ hF₀ (A axes) i o
  let d := S₁.spatialSectionChart bg₁ U₁ hU₁ (g v) (f v) hG₁ hF₁ (A axes) i o
  have hSign : (fderiv ℝ c.sectionMap 0).index - (fderiv ℝ d.sectionMap 0).index =
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
    dsimp only [c, d]
    rw [hFD₀.fderiv, hFD₁.fderiv, hIndex₀, hIndex₁]
    exact hRelative stage i o u v T S hT hS δ hδ.le hδ₁ hRound₀ hRound₁
  refine ⟨c, d, hReal₀, hReal₁, S₀.zero_mem_core, S₁.zero_mem_core, hMap₀, hMap₁,
    S₀.spatialSection_zero bg₀ U₀ hU₀ (g u) (f u) hG₀ hF₀,
    S₁.spatialSection_zero bg₁ U₁ hU₁ (g v) (f v) hG₁ hF₁, ?_, ?_, hSign, ?_⟩
  · dsimp only [c]; rwa [hFD₀.fderiv]
  · dsimp only [d]; rwa [hFD₁.fderiv]
  · obtain ⟨a,b,hClass,hMaslov⟩ := exists_mixedStage_discClass_difference G φ u v
    exact ⟨a,b,hClass,hSign.trans hMaslov⟩

end JainFirst.Pairwise
