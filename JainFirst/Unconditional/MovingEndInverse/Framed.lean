module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Use the original Euclidean state, its moving planes and the frozen framed residual at the actual parameter. -/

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

local instance breakingFramedLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingFramedFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingFramedProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingFramedJet : ProperSpace Jet := by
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


/-- The state calculation has exactly the original two complete chord paths. -/
def EndCoefficients.framed
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (input output : C(ChordInterval,Target))
    (hEnds : ∀ t, P (chordStart,t) = output t ∧ P (chordFinish,t) = input t) :
    FramedSectionAt (Datum T₀) δ Lo Hi LBr HBr input output C.fixed P := by
  let r := C.fixed.radius
  let hr := C.fixed.radius_pos
  let hrle := C.radius_le.trans_eq E.radius.symm
  let S := E.tube.shrink r hr hrle
  have hc : S.map 0 = P := (E.tube.shrink_map_zero r hr hrle).trans E.centre
  have hs := reference_end_support W forward j₀ j₁ K₀ T₀ hj₀
  have ht := reference_end_traces W forward j₀ j₁ K₀ T₀ δ E.toEndChart hδ
  have hb := EndCoefficients.background W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C E
  let bg := hb.choose
  have hg (z : Point) (hz : z ∈ openStrip) (x : Fibre) (hx : x ∈ ball (0:Fibre) r) :
      C.fixed.principal (bg z,x) = S.continuationPrincipalInFrame (Datum T₀) z x ∧
      C.fixed.zeroth (bg z,x) = S.continuationZerothResidualInFrame (Datum T₀) z x := by
    have he : bg z = _ := hb.choose_spec.2.1 z (Ioo_subset_Icc_self hz)
    rw [he]
    exact EndCoefficients.matches W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C E z hz x hx
  have hu (x : StripW1p δ E.planes 4) (hx : x ∈ S.core) : x ∈ E.tube.core :=
    (E.tube.shrink_core_iff r hr hrle (S.core_subset_region hx)).mp hx
  have hv := EndEquation.side_fibres W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hj₀
  refine framedSectionAt_of_restored hδ (Datum T₀) C.fixed S rfl hc hs.1 hs.2
    ?_ ?_ ?_ ?_ E.features (EndCoefficients.feature_mem W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C E)
    E.features_smooth ?_ bg hb.choose_spec.1 hb.choose_spec.2.1 hb.choose_spec.2.2
    (fun z hz x hx ↦ (hg z hz x hx).1) (fun z hz x hx ↦ (hg z hz x hx).2)
    (E.sectionMap (0,0)) ?_ ?_ ?_
  · intro x t
    have h := EndEquation.smaller_ends W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hr hrle x t
    exact ⟨h.1.trans (hEnds t).1,h.2.trans (hEnds t).2⟩
  · intro x hx s
    rw [E.tube.shrink_map r hr hrle hx]
    exact E.sides x (E.tube.shrink_region_subset r hr hrle hx) s
  · intro x hx s v
    have hu' := S.core_subset_region hx
    rw [E.tube.shrink_frame r hr hrle hu' (show ((s,0) : Point) ∈ S₀ from ⟨le_rfl,zero_le_one⟩),
      E.tube.shrink_map r hr hrle hu']
    exact ht.1 x (hu x hx) s v
  · intro x hx s v
    have hu' := S.core_subset_region hx
    rw [E.tube.shrink_frame r hr hrle hu' (show ((s,1) : Point) ∈ S₀ from ⟨zero_le_one,le_rfl⟩),
      E.tube.shrink_map r hr hrle hu']
    exact ht.2 x (hu x hx) s v
  · intro z hz x hx
    rw [C.read]
    exact E.read z hz x (ball_subset_ball hrle hx)
  · filter_upwards [EndEquation.reference_residual W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E 0 E.tube.zero_mem_core,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hq hz
    rw [(hg z hz 0 (mem_ball_self hr)).2,
      S.continuationZerothResidualInFrame_eq_framed_origin (Datum T₀) hz,
      E.tube.shrink_frame r hr hrle S.zero_mem_region (Ioo_subset_Icc_self hz),
      E.tube.shrink_map_zero]
    exact hq
  · intro s x hp hx
    exact (hv s x (ball_subset_ball C.radius_le hx)).1 hp
  · intro s x hp hx
    exact (hv s x (ball_subset_ball C.radius_le hx)).2 hp

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
