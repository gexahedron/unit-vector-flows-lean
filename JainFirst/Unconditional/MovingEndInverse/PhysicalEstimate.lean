module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.PhysicalPhase
public import JainFirst.Unconditional.MovingEndInverse.Vertical
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The actual end derivative on the physical slice, before taking finite maxima. -/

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

local instance breakingPhysicalEstimateLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingPhysicalEstimateFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingPhysicalEstimateProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingPhysicalEstimateJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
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


open NativeSelectedContinuationReadoutDraft Native.StripAnalysis Native.Slice.Block
open NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.MovingCompositionInverse

theorem EndCoefficients.physical_estimate
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (input output : C(ChordInterval,Target))
    (p : ℝ → C(Square,Target)) (E : ∀ R, Equation B (p R))
    (hEnds : ∀ R t, p R (chordStart,t) = output t ∧ p R (chordFinish,t) = input t)
    (side : Bool)
    {i o : C(ChordInterval,Target)} (w : ContinuationStrip (Datum T₀) Lo Hi i o)
    (M : StripLocation incl (Feature × Fibre) δ w LBr HBr) (f : ℝ → Y)
    (hF : ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c M.tube M.state f)
    (hω : form.IsSymplectic)
    {L₀ L₁ : Set Target} (g : HamiltonianChord A L₀ L₁)
    (L H : BraneData I Target) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hg : δ < gap)
    (hSpec : EndSpectralRealization A L H (fun _ x ↦ x) g gap)
    (he : stable (Datum T₀) A Lo Hi LBr HBr L H)
    (h₀ : ∀ t y, A.hamiltonian (t,y) = 0)
    {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ L) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre)
    (hrec : SignedRecovery side hδ J₀ (stripJetOperator 0 V.planes 4
      (stripDirectionalSymbol V.coefficient (breakingSlope side δ))))
    (hj : ((stripJetOperator 0 M.planes 4 (stripSmoothWeightSpliceSymbol M.coefficient δ)).coprod
      ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (fderiv ℝ f 0))).IsInvertible)
    (hp : aligned side w.map u.map p)
    (hs : let U := fun R ↦ EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (E R)
            hj₀ hδ input output (hEnds R)
          ∃ N : NeckChart A g, small U side N) :
    ∃ b > (0 : ℝ), ∀ᶠ R in atTop, EndEquation.sliced W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c (E R)
      (V.tube.frame V.state) J₀ (breakingShift side (2*R)) b := by
  let U := fun R ↦ EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (E R)
      hj₀ hδ input output (hEnds R)
  obtain ⟨N,hN⟩ := hs
  have hc := EndCoefficients.parameter_family W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C
    hj₀ hδ input output p E hEnds side w M f hF hp
  have hv : vertical C.fixed := EndCoefficients.actual_vertical W forward T₀ Kplus Kminus bplus bminus c C
  let T := stripWeightTargetGauge (V := Fibre) δ 4
  let m := T.toContinuousLinearMap.comp (fderiv ℝ f 0)
  let column := fun R ↦ fderiv ℝ (fun σ : ℝ ↦ (E R).sectionMap (0,σ)) 0
  obtain ⟨b,hb,h⟩ := joint U side N hω L H hl hu hl' hu' hδ hg hSpec hv hN he h₀
    w u M V J₀ hrec m hj hp column hc
  exact ⟨b,hb,EndCoefficients.physical_phase W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C
    hj₀ hδ input output p E hEnds side u L H V J₀ hp h⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
