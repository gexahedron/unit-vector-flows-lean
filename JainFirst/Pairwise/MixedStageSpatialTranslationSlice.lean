module

public import JainFirst.Pairwise.MixedStageSpatialTranslationOrbit
public import JainFirst.Pairwise.MixedStageEndAmbientJets
public import JainFirst.Native.StripAnalysis.SliceIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.Strip

/-! The physical longitudinal kernel vector of the original mixed-stage
operator determines a normalized bounded slice of index one less. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "data" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (data axes) stage
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected height datum's genuine ambient end profiles give the actual
translation and exact Fredholm subtraction wherever its spatial derivative
has been shown Fredholm. The weight is fixed before the strip is chosen. -/
theorem exists_mixedStage_uniform_spatialTranslationSlice (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (data axes) hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (data axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (Ch axes stage)) :
    ∃ γ > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage)
      (u : Strip (data axes) i o) (_ : u.Nonstationary)
      (T : StripProductTransport (chordFlowStraightenedMap hω u)) (δ : ℝ), 0 < δ → δ < γ →
      let A := data axes
      let planes := mixedStageSpatialPlanes G φ axes u T
      let g := mixedStageSpatialPrincipal G φ axes u A.complexStructure
      let f := mixedStageSpatialZerothResidual G φ axes u A.complexStructure
      ∀ (S : SpatialStripTube Iₛ (M := P) δ planes)
        (_ : S.compactTube = mixedStageSpatialCompactTube G φ axes u T)
        (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U) (_ : b ∈ boundedCompositionDomain U)
        (_ : ∀ w ∈ closedStrip, b w = mixedStageSpatialJetAt G axes u T w)
        (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
        (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
        let D₀ := S.spatialLinearization b U hU g f hG hF
        D₀.IsFredholm → ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
          (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
            stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
              (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧ orbit ≠ 0 ∧
          StripIndexRealization (B := slice.ker) D₀ slice orbit
            (ContinuousLinearEquiv.refl ℝ slice.ker) (D₀.comp slice.ker.subtypeL) (D₀.index - 1) := by
  obtain ⟨γ, hγ, hAmbient⟩ := exists_mixedStage_uniform_ambientChordJets G φ axes hnd hfinite
  refine ⟨γ, hγ, fun stage i o u hu T δ hδ hδγ ↦ ?_⟩
  let rate := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrγ : rate < γ := by dsimp [rate]; linarith
  dsimp only
  intro S hTube b U hU hBg hJet hG hF hFred
  obtain ⟨orbit, slice, hJetRaw, hNonzero, hNorm, hKernel⟩ :=
    exists_mixedStageSpatialTranslationOrbit_of_ambientChordJets G φ axes u T hu hδr
      (hAmbient stage i o u rate (hδ.trans hδr) hrγ) S hTube b U hU hBg hJet hG hF
  exact ⟨orbit, slice, hJetRaw, hNonzero,
    (stripIndexRealization_of_normalized_kernel _ slice orbit hNorm hKernel hFred).1⟩

end JainFirst.Pairwise
