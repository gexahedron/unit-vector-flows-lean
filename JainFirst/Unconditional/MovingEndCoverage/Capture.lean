module

public import JainFirst.Unconditional.MovingEndCoverage.Unique
public import JainFirst.Unconditional.MovingEndCoverage.PhaseExact

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! A uniform neighborhood of the physical preglue in which the map and its true neck parameter are both determined. -/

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

local instance coveringCaptureLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance coveringCaptureFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveringCaptureProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coveringCaptureJet : ProperSpace Jet := by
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

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
  (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)



open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

variable (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (input output : C(ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (hEnds : ∀ t, P (chordStart,t) = output t ∧ P (chordFinish,t) = input t)
    {Q : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (L : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B Q)
    (hl : ∀ t, Q (chordStart,t) = output t ∧ Q (chordFinish,t) = input t)

set_option quotPrecheck false
local notation "frameAt" M:max h:max =>
  (EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C M
    hj₀ hδ input output h)


open JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingZeroReadback
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local notation "back" T:max m:max => sectionGaugePhysicalMap W forward T T₀ m
local notation "move" T:max => relativeMovingTube W forward E.tube T₀ T
local notation "atVal" => (EndEquation.atPoint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E)
local notation "tracks" T:max => (fun q ↦ cobordismFixedBoundaryLower (profile W forward T q) K₀)
local notation "native" T:max => ContinuationStrip (Datum T) (tracks T) Hi input output


open JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Unconditional.ContinuationLimitUniqueness

local notation "IP" => 𝓘(ℝ,Point)
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
  (ModelWithCorners.prod IP I) (Point × Fibre) (Point × Target) ∞
local notation "patch" M:max h:max => ((frameAt M h).tube)


theorem capture_nearby (hn : FullFibreReadoutNatural B.readout)
    {L₀ L₁ : Set Target} {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y)
    (F H : BraneData I Target)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ F) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre) (b : ℝ)
    (hb : ∀ z ∈ tsupport J₀.cutoff, (z-(b,0)).1 ∈ sourceTails (|T₀|+2) ∧
      stripMap u.map z = stripMap P (z-(b,0)))
    (G : PhaseChart)
    (hG : G.source = Floer.openStrip ×ˢ ball (0:Fibre) (patch E hEnds).radius)
    (hg : (G : Point × Fibre → Point × Target) = fun p ↦ (p.1,(patch E hEnds).tube p))
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁)) {η : ℝ} (hη : 0 < η) :
    ∃ d > (0:ℝ), ∀ {q₀ : C(Square,Target)} (M : Equation B q₀)
        (_he : ∀ t, q₀ (chordStart,t) = output t ∧ q₀ (chordFinish,t) = input t)
        (a : ℝ), (∀ z ∈ tsupport J₀.cutoff, (z-(a,0)).1 ∈ sourceTails (|T₀|+2) ∧
          stripMap u.map z = stripMap q₀ (z-(a,0))) →
        ∀ {T : ℝ}, |T-T₀| < min 1 η →
        ∀ v : native T,
          MemLp (stripJet δ (fun z : Point ↦
            incl (stripMap (back T v.map) z) - incl (stripMap q₀ z))) 4 ν →
          dist (back T v.map) q₀ < d →
          variablePhase («I» := I) J₀.cutoff (V.testField (frameAt E hEnds) J₀ b) G b
            (physicalTranslate a (physicalReadback v.map)) = 0 →
          ∀ {k ρ : ℝ} {Y : StripW1p δ M.planes 4 × ℝ},
            EndEquation.Corrected W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c M (V.tube.frame V.state)
              J₀ a k ρ η Y →
            T₀+Y.2 = T ∧ (relativeMovingTube W forward M.tube T₀ (T₀+Y.2)).map Y.1 = v.map := by
  obtain ⟨r, hr, hphase⟩ := phase_exact W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C E hj₀ hδ input output hEnds
    hn u F H V J₀ b hb G hG hg
  obtain ⟨d,hd,hrec⟩ := recover_reference W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C hj₀ hδ input output hc₀ hc₁ (lt_min hr hη)
  refine ⟨d, hd, ?_⟩
  intro q₀ M he a ha T ht v hj hnear hnorm k ρ Y hY
  have hs : ContMDiffOn IP I ∞ (stripMap (back T v.map)) S₀ :=
    back_smooth W forward j₁ K₀ T₀ Kplus Kminus bplus bminus c input output v
  obtain ⟨s,hreg,hmap,hcore,hsmall⟩ := hrec M he _ hs
    (fun s ↦ (sectionGaugePhysicalMap_lower_iff W forward T T₀ v.map _ K₀).mpr (v.atLower _))
    (fun s ↦ by rw [sectionGaugePhysicalMap_upper]; exact v.atUpper _) hj hnear
  have hT : T ∈ Ioo (T₀-1) (T₀+1) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (lt_min_iff.mp ht).1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hr',hη'⟩ := lt_min_iff.mp hsmall
  exact unique_reference W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C M hj₀ hδ input output he J₀
    (V.tube.frame V.state) hY v ht hreg hcore hmap hη'
    ((hphase M he a ha hT v.map s hreg hmap hr').trans hnorm)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
