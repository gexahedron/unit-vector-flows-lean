module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Index
public import JainFirst.Unconditional.MovingEndInverse.Adopt
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Index agreement between the regular chart and the centred physical strip at the same finite neck. -/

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

local instance breakingIndexAtLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingIndexAtFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingIndexAtProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingIndexAtJet : ProperSpace Jet := by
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


open NativeSelectedContinuationReadoutDraft Native.StripAnalysis
variable {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {t : ℝ} {D₀ : ContinuationData form}
  {u : ContinuationStrip D₀ (fun q ↦ cobordismFixedBoundaryLower (profile W forward t q) K₀)
    (fun _ ↦ range j₁) input output}
  (C : MovingReferenceReadout W forward j₀ j₁ K₀ t u δ)

local notation "Tube" => relativeMovingTube W forward C.tube t T₀
local notation "State" => StripW1p δ C.planes 4
local notation "Img" => FrameImage Fibre Ambient (Feature × Fibre)
local notation "Reader" => (fun b : Feature × Fibre ↦
  relativePhysicalReadout W forward t C.clock C.readout (T₀,b))

open JainFirst.Unconditional.ContinuationActualIndexAttachment

theorem MovingReferenceReadout.same_index
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ)
    (x : State) (hx : x ∈ C.tube.core)
    {D' : ContinuationData form} (v : ContinuationStrip D' Lo Hi input output)
    (he : (Tube).map x = v.map) (hEnd : ContinuationStripFullEndJets v δ)
    (C' : MovingReferenceReadout W forward j₀ j₁ K₀ T₀ v δ)
    {L : StripW1p δ C'.planes 4 →L[ℝ] Y}
    (hL : IsPhysicalState (relativeMovingTube W forward C'.tube T₀ T₀) D' L)
    (hf : L.IsFredholm)
    {g : Img} {q : Point → Feature × Fibre} (hg : g.Represents incl (Tube) x q)
    {N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν}
    (hN : ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, N z j =
      (Tube).shiftedPairFirstJet (memberPointModel D' z) ((Tube).fullBoundedValue x) z j) :
    (stripJetOperator δ C.planes 4 N).IsFredholm ∧
    (stripJetOperator δ C.planes 4 N).index = L.index := by
  let U := relativeMovingTube W forward C'.tube T₀ T₀
  have he' : U.map 0 = v.map :=
    (relativeMovingTube_map_reference W forward C'.tube T₀ 0).trans C'.map_zero
  have ht : T₀ ∈ Ioo (T₀-1) (T₀+1) := by constructor <;> linarith
  obtain ⟨_,_,g',hg'⟩ := MovingReferenceReadout.adopt W forward j₀ j₁ K₀ T₀ δ
    C' hδ ht 0 C'.tube.zero_mem_region v he' hEnd
  have hm : matchingTraces (Tube) x U 0 := by
    intro s
    constructor
    · intro a
      rw [C.relativeTube_lower_tangent W forward T₀ x hx s a,
        C'.relativeTube_lower_tangent W forward T₀ 0 C'.tube.zero_mem_core s a,he,he']
    · intro a
      rw [C.relativeTube_upper_tangent W forward T₀ x hx s a,
        C'.relativeTube_upper_tangent W forward T₀ 0 C'.tube.zero_mem_core s a,he,he']
  exact hg.state_index hg' hω hx v he he' hm hδ hN hL hf

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
