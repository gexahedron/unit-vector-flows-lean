module

public import JainFirst.Pairwise.MixedStageCompatibleCoreFredholm
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationOrbit
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationAmbientJets
public import JainFirst.Native.StripAnalysis.SliceIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.Strip

/-!
# Translation and index subtraction in an actual compatible-core section

For the selected height Hamiltonian only open neighbourhoods of the chord
graphs need the round structure. The genuine translation is shown to lie
in the kernel of the actual weighted nonlinear section's derivative; a
normalized linear slice subtracts exactly one from that Fredholm index.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 175000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "Width" => Icc (0 : ℝ) 1
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "ι" => sphereProductInclusion D
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected original nonlinear tube, actual derivative, genuine ambient
translation jet, and normalized codimension-one slice at the same weight. -/
@[expose] def MixedStageCompatibleCoreTranslationSliceAt (axes : D → Vec3)
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage}
    (u : Strip A i o) (δ : ℝ) : Prop :=
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let w := m.straightened axes
  ∃ (T : StripProductTransport w) (b : Point →ᵇ Jets),
    (∀ z ∈ closedStrip, b z = mixedStageCompatibleCoreSpatialJetAt G axes m T z) ∧
    let planes := mixedStageCompatibleCoreSpatialPlanes G φ axes m T
    let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure
    let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure
    ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
      (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
      (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
      b ∈ boundedCompositionDomain U ∧ S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T ∧
      S.map 0 = u.map ∧
      let c := S.spatialSectionChart b U hU g f hG hF A i o
      let L := S.spatialLinearization b U hU g f hG hF
      let J₀ := (mixedStageCompatibleCoreSpatialReferenceComplex G axes m).toLinearMap.toContinuousLinearMap
      let R := stripConstantPrincipal J₀ δ planes 4
      c.SectionRealized A i o B₀ (nativeStageBrane stage) ∧ HasFDerivAt c.sectionMap L 0 ∧
      L.IsFredholm ∧ R.IsFredholm ∧ L.index = R.index ∧
      ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
        (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
          stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
        orbit ≠ 0 ∧ slice orbit = 1 ∧ L orbit = 0 ∧
        StripIndexRealization (B := slice.ker) L slice orbit
          (ContinuousLinearEquiv.refl ℝ slice.ker) (L.comp slice.ker.subtypeL) (R.index - 1)

/-- The actual translation and its linear slice are attached to the very
same realized derivative provided by the compatible-core Fredholm theorem. -/
theorem mixedStageCompatibleCoreTranslationSliceAt_of_fredholm_and_ambientChordJets
    (axes : D → Vec3) {A : StripData σ} (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {stage : Finset E} {i o : mixedStageChord G A stage} (u : Strip A i o) (hu : u.Nonstationary)
    {δ rate : ℝ} (hrate : δ < rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then o else i).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
        C * Real.exp (-rate * |s|))
    (hFred : MixedStageCompatibleCoreFredholmAt G φ axes u δ) :
    MixedStageCompatibleCoreTranslationSliceAt G φ axes u δ := by
  obtain ⟨T, b, hb, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFD, hL, hIdx, hR⟩ := hFred
  obtain ⟨orbit, slice, hJet, hNonzero, hNorm, hKernel⟩ :=
    exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets G φ axes u T hH hu hrate hEnd
      S hTube b U hU hBg hb hG hF
  refine ⟨T, b, hb, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFD, hL, hR, hIdx,
    orbit, slice, hJet, hNonzero, hNorm, hKernel, ?_⟩
  have h := (stripIndexRealization_of_normalized_kernel _ slice orbit hNorm hKernel hL).1
  rwa [hIdx] at h

/-- For each actual datum with the fixed height Hamiltonian and round chord
neighbourhoods, one positive weight window works before choosing any
proper stage, ordered chords, or nonstationary strip. -/
theorem exists_mixedStageCompatibleCore_uniform_translationSlice (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, ND (mixedStageRoundData axes) stage)
    (hfinite : ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData axes) stage))
    (A : StripData σ) (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRound : ∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) :
    ∃ κ > (0 : ℝ), ∀ (stage : Finset E) (i o : mixedStageChord G A stage)
      (u : Strip A i o), u.Nonstationary →
      ∀ δ : ℝ, 0 < δ → δ < κ → MixedStageCompatibleCoreTranslationSliceAt G φ axes u δ := by
  obtain ⟨ε, hε, hFred⟩ := exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts
    G φ axes hnd hfinite
  obtain ⟨γ, hγ, hEnds⟩ := exists_mixedStageCompatibleCoreTranslation_uniform_ambientChordJets
    G φ axes hnd hfinite hH hRound
  refine ⟨min ε γ, lt_min hε hγ, fun stage i o u hu δ hδ hδκ ↦ ?_⟩
  have hδε := hδκ.trans_le (min_le_left ε γ)
  have hδγ := hδκ.trans_le (min_le_right ε γ)
  let rate := (δ + γ) / 2
  have hδr : δ < rate := by dsimp [rate]; linarith
  have hrγ : rate < γ := by dsimp [rate]; linarith
  exact mixedStageCompatibleCoreTranslationSliceAt_of_fredholm_and_ambientChordJets G φ axes hH u hu hδr
    (hEnds stage i o u rate (hδ.trans hδr) hrγ)
    (hFred A hH hRound stage i o u δ hδ hδε)

end JainFirst.Pairwise
