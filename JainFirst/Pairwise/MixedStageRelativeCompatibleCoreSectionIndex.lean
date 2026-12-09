module

public import JainFirst.Pairwise.MixedStageCompatibleCoreFredholm
public import JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate
import all JainFirst.Pairwise.MixedStageCompatibleCoreFredholm
public import JainFirst.Pairwise.MixedStageRelativeCompatibleCoreIndex
public import JainFirst.Pairwise.MixedStageDiscClassDifference

/-!
# The native signed integer on the actual compatible-core mixed strips

Recover the certificate of the very same physical transport selected
by the unchanged weighted Fredholm theorem. The relative measured theorem therefore
applies to the exact original weighted nonlinear derivatives, for the
selected height but a possibly nonround compatible core. The signed class
evaluation is also the sum of the two literal ordinary disc contributions.
-/

public noncomputable section

open CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Analysis Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "σ" => sphereProductForm Dt
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "C" A:max stage:max => mixedStageChord G A stage
local notation "L" => graphBranes G φ Floer.V2.Label.vertex
local notation "A₀" a:max => mixedStageRoundData a
local notation "side" b:max => (ite (b = true) chordFinish chordStart)

local instance mixedStageRelativeCompatibleCoreSectionIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected height may be independently fixed for other counting
constructions. A common positive weight interval precedes the compatible
core and both actual strips; at the two original section zeros the index
difference is the full signed class winding and the disc-class change. -/
theorem exists_mixedStageRelativeCompatibleCoreSectionIndex_eq_disc [Nonempty Dt] (axes : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (A₀ axes) hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (A₀ axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (C (A₀ axes) stage)) :
    ∃ ε > (0 : ℝ), ∀ (A : StripData σ),
      A.hamiltonian = (A₀ axes).hamiltonian →
      (∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∀ (stage : Finset E) (i o : C A stage) (u v : Strip A i o) (δ : ℝ), 0 < δ → δ < ε →
        ∃ (c d : StripSectionChart A i o 4 δ),
          c.SectionRealized A i o L (nativeStageBrane stage) ∧
          d.SectionRealized A i o L (nativeStageBrane stage) ∧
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
  obtain ⟨ε₀, hε₀, hCharts⟩ := exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts
    G φ axes hnd hfinite
  obtain ⟨ε₁, hε₁, hRelative⟩ := exists_mixedStageRelativeCompatibleCoreIndex_eq_native G φ axes hnd hfinite
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun A hH hRound stage i o u v δ hδ hδε ↦ ?_⟩
  have hδ₀ := hδε.trans_le (min_le_left ε₀ ε₁)
  have hδ₁ := hδε.trans_le (min_le_right ε₀ ε₁)
  obtain ⟨T, bg₀, _, S₀, U₀, hU₀, hG₀, hF₀, _, _, hMap₀, hReal₀, hFD₀, hFred₀, hIndex₀, hRound₀⟩ :=
    hCharts A hH hRound stage i o u δ hδ hδ₀
  obtain ⟨S, bg₁, _, S₁, U₁, hU₁, hG₁, hF₁, _, _, hMap₁, hReal₁, hFD₁, hFred₁, hIndex₁, hRound₁⟩ :=
    hCharts A hH hRound stage i o v δ hδ hδ₀
  let aEnd (positive : Bool) := (if positive then i else o).val chordStart
  have hEnd (w : Strip A i o) (positive : Bool) (t : ChordInterval) :
      (MixedStageCompatibleCoreMap.ofStrip G w).straightened axes (side positive,t) = aEnd positive := by
    rw [MixedStageCompatibleCoreMap.straightened_ofStrip_eq axes hH w]
    cases positive
    · exact chordFlowStraightenedMap_atOutput hω w t
    · exact chordFlowStraightenedMap_atInput hω w t
  have hT := T.certifiedTails_of_constantEnds aEnd (hEnd u)
  have hS := S.certifiedTails_of_constantEnds aEnd (hEnd v)
  let g (w : Strip A i o) := mixedStageCompatibleCoreSpatialPrincipal G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G w) A.complexStructure
  let f (w : Strip A i o) := mixedStageCompatibleCoreSpatialZerothResidual G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G w) A.complexStructure
  let c := S₀.spatialSectionChart bg₀ U₀ hU₀ (g u) (f u) hG₀ hF₀ A i o
  let d := S₁.spatialSectionChart bg₁ U₁ hU₁ (g v) (f v) hG₁ hF₁ A i o
  have hJu := mixedStageCompatibleCoreSpatialReferenceComplex_matrix G axes (MixedStageCompatibleCoreMap.ofStrip G u)
  have hJv := mixedStageCompatibleCoreSpatialReferenceComplex_matrix G axes (MixedStageCompatibleCoreMap.ofStrip G v)
  rw [hJu] at hRound₀
  rw [hJv] at hRound₁
  have hSign : (fderiv ℝ c.sectionMap 0).index - (fderiv ℝ d.sectionMap 0).index =
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
    dsimp only [c, d]
    rw [hFD₀.fderiv, hFD₁.fderiv, hIndex₀, hIndex₁, hJu, hJv]
    exact hRelative A hH hRound stage i o u v T S hT hS δ hδ.le hδ₁ hRound₀ hRound₁
  refine ⟨c, d, hReal₀, hReal₁, S₀.zero_mem_core, S₁.zero_mem_core, hMap₀, hMap₁,
    S₀.spatialSection_zero bg₀ U₀ hU₀ (g u) (f u) hG₀ hF₀,
    S₁.spatialSection_zero bg₁ U₁ hU₁ (g v) (f v) hG₁ hF₁, ?_, ?_, hSign, ?_⟩
  · dsimp only [c]; rwa [hFD₀.fderiv]
  · dsimp only [d]; rwa [hFD₁.fderiv]
  · obtain ⟨a,b,hClass,hMaslov⟩ := exists_mixedStage_discClass_difference G φ u v
    exact ⟨a,b,hClass,hSign.trans hMaslov⟩

end JainFirst.Pairwise
