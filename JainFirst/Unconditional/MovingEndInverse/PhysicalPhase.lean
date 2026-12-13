module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.ParameterFamily
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The sole phase integrates the physical displacement in the translated autonomous frame. -/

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

local instance breakingPhysicalPhaseLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingPhysicalPhaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingPhysicalPhaseProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingPhysicalPhaseJet : ProperSpace Jet := by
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


def EndEquation.sliced (E : Equation B P) (V : Point → Fibre ≃L[ℝ] Fibre)
    (J₀ : InteriorPhaseTest Fibre) (a b : ℝ) : Prop :=
  ∃ phase : StripW1p δ E.planes 4 →L[ℝ] ℝ,
    (∀ x, phase x = ∫ z, J₀.cutoff (z+(a,0)) * (Real.exp (-δ * |z.1|) *
      J₀.covector (V (z+(a,0)) ((E.tube.frame 0 z).symm (x.val z).1))) ∂ν) ∧
    HasPhysicalJointInverse phase (fderiv ℝ E.sectionMap 0) b

theorem EndCoefficients.physical_phase
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (input output : C(ChordInterval,Target))
    (p : ℝ → C(Square,Target)) (E : ∀ R, Equation B (p R))
    (hEnds : ∀ R t, p R (chordStart,t) = output t ∧ p R (chordFinish,t) = input t)
    (side : Bool)
    {L₀ L₁ : Set Target} {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y)
    (L H : BraneData I Target)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ L) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre)
    {w : C(Square,Target)} (hp : aligned side w u.map p) {b : ℝ}
    (h : let U := fun R ↦ EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (E R)
           hj₀ hδ input output (hEnds R)
         ∀ᶠ R in atTop,
           HasPhysicalJointInverse
             ((V.phaseFrame (U R) (breakingShift side (2*R))).test J₀ hδ (breakingShift side (2*R)))
             ((stripJetOperator δ (U R).planes 4 (U R).stateSymbol).coprod
               (fderiv ℝ (fun σ : ℝ ↦ (E R).sectionMap (0,σ)) 0)) b) :
    ∀ᶠ R in atTop, EndEquation.sliced W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c (E R)
      (V.tube.frame V.state) J₀ (breakingShift side (2*R)) b := by
  let U := fun R ↦ EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (E R)
      hj₀ hδ input output (hEnds R)
  filter_upwards [hp.2,h,StripLocation.orbit_support side J₀] with R hR he hs
  let a := breakingShift side (2*R)
  refine ⟨(V.phaseFrame (U R) a).test J₀ hδ a,?_,?_⟩
  · intro x
    rw [PhaseFrame.test_apply]
    apply integral_congr_ae
    filter_upwards [stripOpen_ae] with z hz
    by_cases hmem : z+(a,0) ∈ tsupport J₀.cutoff
    · obtain ⟨hy,h'⟩ := hs z hmem
      have ha := hR _ hy
      dsimp only at ha
      rw [h'] at ha
      have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
      have hf : ((U R).tube.frame 0 z : Fibre ≃L[ℝ] Fibre) = (E R).tube.frame 0 z :=
        (E R).tube.shrink_frame _ C.fixed.radius_pos (C.radius_le.trans_eq (E R).radius.symm)
          (U R).tube.zero_mem_region hc
      have hm (v : Fibre) : (V.phaseFrame (U R) a).read z v =
          V.tube.frame V.state (z+(a,0)) (((U R).tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm v) :=
        V.phase_frame_apply (U R) a hc ha v
      rw [hm,hf]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hmem,zero_mul,zero_mul]
  · rw [EndCoefficients.derivative W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (E R) hj₀ hδ input output (hEnds R)]
    exact he

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
