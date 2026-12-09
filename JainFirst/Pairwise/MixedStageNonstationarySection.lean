module

public import JainFirst.Pairwise.MixedStageSpatialFredholm
public import JainFirst.Pairwise.MixedStageSpatialTranslationSlice
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.Strip

/-! One genuine selected height Hamiltonian realizes the actual Fredholm
section, its round integer index, and its physical translation subtraction
on the same common positive weight interval for every intermediate stage. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "data" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (data axes) stage
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The nonstationary chart, full derivative and sliced derivative all share
one physical tube and the literal weighted moving trace domain. -/
def MixedStageNonstationarySectionAt (axes : D → Vec3)
    {stage : Finset E} {i o : Ch axes stage} (u : Strip (data axes) i o) (δ : ℝ) : Prop :=
  let A := data axes
  ∃ (T : StripProductTransport (chordFlowStraightenedMap hω u)) (b : Point →ᵇ Jets),
    let planes := mixedStageSpatialPlanes G φ axes u T
    let g := mixedStageSpatialPrincipal G φ axes u A.complexStructure
    let f := mixedStageSpatialZerothResidual G φ axes u A.complexStructure
    ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
      (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
      (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
      S.compactTube = mixedStageSpatialCompactTube G φ axes u T ∧ S.map 0 = u.map ∧
      let c := S.spatialSectionChart b U hU g f hG hF A i o
      let D₀ := S.spatialLinearization b U hU g f hG hF
      let Jr := (mixedStageSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap
      c.SectionRealized A i o B₀ (nativeStageBrane stage) ∧ HasFDerivAt c.sectionMap D₀ 0 ∧
      D₀.IsFredholm ∧ D₀.index = (stripConstantPrincipal Jr δ planes 4).index ∧
      ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
        (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
          stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧ orbit ≠ 0 ∧
        StripIndexRealization (B := slice.ker) D₀ slice orbit
          (ContinuousLinearEquiv.refl ℝ slice.ker) (D₀.comp slice.ker.subtypeL)
          ((stripConstantPrincipal Jr δ planes 4).index - 1)

/-- All native nonstationary solutions from one selected height family have
actual normalized translation slices, with index exactly one below the full
round-model index. The same chosen weights lie below the genuine chord gaps. -/
theorem exists_mixedStage_uniform_nonstationarySection :
    ∃ axes : D → Vec3, let A := data axes
      ∃ ε > (0 : ℝ), ∃ gap : ∀ stage : Finset E, Ch axes stage → ℝ,
        (∀ stage (g : Ch axes stage), ε < gap stage g ∧
          EndSpectralRealization A B₀ (nativeStageBrane stage) (chordFlow A 0) g (gap stage g)) ∧
        ∀ (stage : Finset E) (i o : Ch axes stage) (u : Strip A i o), u.Nonstationary →
          ∀ δ : ℝ, 0 < δ → δ < ε → MixedStageNonstationarySectionAt G φ axes u δ := by
  obtain ⟨axes, hnd, hfinite, ε₀, hε₀, gap, hSpec⟩ :=
    exists_mixedStage_uniform_spectralWeight G φ (roundReferenceStripData D)
  obtain ⟨ε₁, hε₁, hFred⟩ :=
    exists_mixedStage_fredholm_spatialSectionCharts_of_nondegenerate G φ axes hnd hfinite
  obtain ⟨ε₂, hε₂, hSlice⟩ := exists_mixedStage_uniform_spatialTranslationSlice G φ axes hnd hfinite
  let ε := min ε₀ (min ε₁ ε₂)
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ hε₂)
  refine ⟨axes, ε, hε, gap, fun stage g ↦ ?_, ?_⟩
  · exact ⟨(min_le_left _ _).trans_lt (hSpec stage g).1.2, (hSpec stage g).2⟩
  · intro stage i o u hu δ hδ hsmall
    have hδ₁ : δ < ε₁ := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ₂ : δ < ε₂ := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨T, _, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hDiff, hFred', hIndex, _⟩ :=
      hFred stage i o u δ hδ hδ₁
    obtain ⟨orbit, slice, hRaw, hNZ, hSl⟩ := hSlice stage i o u hu T δ hδ hδ₂
      S hTube b U hU hBg hJet hG hF hFred'
    refine ⟨T, b, S, U, hU, hG, hF, hTube, hMap, hReal, hDiff, hFred', hIndex, orbit, slice, hRaw, hNZ, ?_⟩
    rw [← hIndex]
    exact hSl

end JainFirst.Pairwise
