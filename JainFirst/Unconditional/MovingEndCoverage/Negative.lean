module

public import JainFirst.Unconditional.MovingEndCoverage.Covers
public import JainFirst.Unconditional.MovingEndCoverage.Distance
public import JainFirst.Unconditional.MovingEndCoverage.Shear
public import JainFirst.Unconditional.MovingEndCoverage.BackJet

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Cover the negative end after choosing the original normalized correction tail. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance coveringNegativeLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance coveringNegativeFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveringNegativeProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance coveringNegativeJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

local notation "Lo" => (fun q ↦ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀)
local notation "Hi" => (fun _ : ChordInterval ↦ range j₁)
set_option quotPrecheck false in
local notation "LBr" => (fun q : ChordInterval ↦
  (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (q,chordStart)))
set_option quotPrecheck false in
local notation "HBr" => (fun q : ChordInterval ↦
  (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (q,chordFinish)))

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

variable (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (input output : C(ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere)))
set_option quotPrecheck false
open JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingZeroReadback
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local notation "back" T:max m:max => sectionGaugePhysicalMap W forward T T₀ m
local notation "tracks" T:max => (fun q ↦ cobordismFixedBoundaryLower (profile W forward T q) K₀)
local notation "native" T:max => ContinuationStrip (Datum T) (tracks T) Hi input output


open JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Unconditional.ContinuationLimitUniqueness

local notation "IP" => 𝓘(ℝ,Point)
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
  (ModelWithCorners.prod IP I) (Point × Fibre) (Point × Target) ∞


open JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData


open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationChordMatching

include hj₀ hδ in
theorem negative_coverage
    (hω : form.IsNondegenerate) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {L₀ L₁ : Set Target} {x y : HamiltonianChord A L₀ L₁}
    (C : ChordFlowCoordinates A L₀ L₁ x.val Z)
    {i : HamiltonianChord A L₀ L₁}
    (w : ContinuationStrip (Datum T₀) Lo Hi i.val x.val) (u : Strip A x y)
    (hw : ContinuationStripFullEndJets w δ) (hu : ContinuationStripFullEndJets u.toContinuation δ)
    {N : ℝ} (hN : NegativeBreakingPreglueAt C w u N)
    (X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c u.map w.map (negativeBreakingPreglue C w u) (fun t ↦ -t))
    (hn : FullFibreReadoutNatural X.bounds.readout)
    (F H : BraneData I Target)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ F) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre) (hr : unit_response u (V.tube.frame V.state) J₀)
    {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ R in atTop, EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
      X (V.tube.frame V.state) J₀ false k R)
    {paths : Set C(ChordInterval,Target)} (hF : paths.Finite)
    (hout : y.val ∈ paths) (hm : x.val ∈ paths) (hin : i.val ∈ paths)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ v : ContinuationStrip (Datum t) (tracks t) Hi i.val y.val,
      ContinuationStripFullEndJets v δ)
    (hnear : ∀ T : ℕ → ℝ, (∀ n, 0 ≤ T n) → Tendsto T atTop (𝓝 T₀) →
      ∀ (v : ∀ n, ContinuationStrip (Datum (T n)) (tracks (T n)) Hi i.val y.val)
        (a : ℕ → ℝ), Tendsto (fun n ↦ |a n|) atTop atTop →
        SmoothReading («I» := I) (fun n ↦ (v n).map) (fun _ ↦ 0) w.map →
        SmoothReading («I» := I) (fun n ↦ (v n).map) a u.map →
        Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (w.energy + u.toContinuation.energy)) →
        ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
          B ≤ |s| → B ≤ |s-a n| → ∃ p ∈ paths, dist (slice (v n) s) p < ε) :
    ∃ Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X (V.tube.frame V.state) J₀ false k,
      EndTail.Covers W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c i.val y.val Q w.map u.map (w.energy + u.toContinuation.energy) := by
  have hoff := EndFamilyAt.negative_offset W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c hj₀ hω hδ C w u hw hu hN X
  obtain ⟨Q⟩ := EndFamilyAt.tail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X hω hδ (V.tube.frame V.state) J₀ false hk hi hoff
  refine ⟨Q,?_⟩
  intro T hT ht v a ha hcentral haut henergy
  have hea : ∀ᶠ R in atTop, ∀ t, negativeBreakingPreglue C w u R (chordStart,t) = y.val t ∧
      negativeBreakingPreglue C w u R (chordFinish,t) = i.val t := by
    filter_upwards [eventually_ge_atTop N] with R hR t
    exact ⟨(hN.at_length R hR).atOutput t,(hN.at_length R hR).atInput t⟩
  refine capture_tail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c hj₀ hδ i.val y.val hω hc₀ hc₁ hn u F H V J₀ hr false Q hea
    (negative_support C J₀ T₀ w u hN) T ht v a ha haut.values ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with R hR n hT'
    have hG := hN.at_length R hR
    refine back_jet W forward j₁ K₀ T₀ δ Kplus Kminus bplus bminus c (x := i) (y := y)
      u.toContinuation w hu hw hT' (v n) (hv _ (hT n) (v n)) R 0 (R/2+1) (-(R/2)+1) _ hG.smooth ?_ ?_
    · intro z hz h
      exact hG.beyond z hz (by linarith)
    · intro z hz h
      rw [show ((0,0) : Point) = 0 from rfl,sub_zero]
      exact hG.central z hz h
  · intro R hR he ht'
    have hesc : Tendsto (fun n ↦ |a n|) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ neg_le_abs (a n)) (tendsto_neg_atBot_atTop.comp ha)
    let _ := FiniteDimensional.proper ℝ Z
    have hdist := negative_distance (D := fun n ↦ Datum (T n)) (l := fun n ↦ tracks (T n)) (h := fun _ ↦ Hi)
      C w u hN v hcentral.values a ha hF hout hm hin
      (hnear T hT ht v a hesc hcentral haut henergy) R hR he ht'
    have hret := gauge_uniform_on_centre W forward ht (fun n ↦ (v n).map) w.map hcentral.values
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle _ (v n).map _) (by simpa only [add_zero] using hret.add hdist)


end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
