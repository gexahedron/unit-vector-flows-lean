module

public import JainFirst.Unconditional.MovingEndCoverage.Link
public import JainFirst.Unconditional.MovingEndCoverage.Tail

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! A recovered reference coordinate gives an exact zero for the genuine parameter increment. -/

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

local instance coveringZeroLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coveringZeroFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveringZeroProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coveringZeroJet : ProperSpace Jet := by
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


theorem recovered_zero {T : ℝ} (v : native T)
    {σ : ℝ} (hT : T = T₀ + σ) (hσ : σ ∈ Ioo (-1:ℝ) 1)
    {x : StripW1p δ (frameAt E hEnds).planes 4}
    (hx : x ∈ (frameAt E hEnds).tube.region)
    (hcore : x ∈ (frameAt E hEnds).tube.core)
    (hmap : (frameAt E hEnds).tube.map x = back T v.map) :
    E.sectionMap (x,σ) = 0 ∧ (move (T₀+σ)).map x = v.map := by
  subst T
  have hc : x ∈ E.tube.core := (E.tube.shrink_core_iff C.fixed.radius C.fixed.radius_pos
    (C.radius_le.trans_eq E.radius.symm) hx).mp hcore
  have h : E.tube.map x = back (T₀+σ) v.map :=
    (E.tube.shrink_map C.fixed.radius C.fixed.radius_pos
      (C.radius_le.trans_eq E.radius.symm) hx).symm.trans hmap
  have he : (move (T₀+σ)).map x = v.map := by
    rw [relativeMovingTube_map,h,sectionGaugePhysicalMap_inverse]
  refine ⟨?_,he⟩
  apply Lp.ext
  filter_upwards [E.residual x hc σ hσ, JainFirst.Floer.openStrip_ae,Lp.coeFn_zero Fibre 4 ν]
    with z hz hzo h0
  have hr : continuationNativeResidual (Datum (T₀+σ)) ((move (T₀+σ)).map x) z = 0 := by
    rw [he]
    exact continuationNativeResidual_eq_zero_of_strip v hzo
  rw [hz, h0, hr, _root_.map_zero, smul_zero]
  rfl

theorem point_control {x : StripW1p δ E.planes 4} {η σ : ℝ}
    (hx : ‖E.tube.fullBoundedValue x‖ < η) (hσ : |σ| < η) (z : Point) :
    ‖atVal z (x,σ)‖ ≤ η := by
  change ‖(E.tube.fullBoundedValue x z,σ)‖ ≤ η
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (((E.tube.fullBoundedValue x).norm_coe_le_norm z).trans hx.le) hσ.le

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
