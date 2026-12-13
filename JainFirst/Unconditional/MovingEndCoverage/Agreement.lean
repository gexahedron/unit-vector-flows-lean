module

public import JainFirst.Unconditional.MovingEndCoverage.Exterior
public import JainFirst.Unconditional.MovingEndCoverage.Transport
public import JainFirst.Unconditional.MovingEndInverse.Framed

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! A change between two retained frames on the same exterior preserves the complete physical displacement. -/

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

local instance coveringAgreementLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coveringAgreementFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveringAgreementProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coveringAgreementJet : ProperSpace Jet := by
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


theorem matched_exterior
    (hn : FullFibreReadoutNatural B.readout)
    {p q : Point} (hp : p ∈ S₀) (hq : q ∈ S₀)
    (hp' : p.1 ∈ sourceTails (|T₀|+2)) (hq' : q.1 ∈ sourceTails (|T₀|+2))
    (htt : p.2 = q.2) (hcen : stripMap P p = stripMap Q q)
    {w v : Fibre} (hw : w ∈ ball (0:Fibre) C.fixed.radius)
    (hv : v ∈ ball (0:Fibre) C.fixed.radius)
    (he : fiberDerivative C.fixed.readout (stripMap (frameAt E hEnds).features p,0) w =
      fiberDerivative C.fixed.readout (stripMap (frameAt L hl).features q,0) v) :
    (frameAt E hEnds).tube.tube (p,w) = (frameAt L hl).tube.tube (q,v) := by
  let S := frameAt E hEnds
  let T := frameAt L hl
  have ht := congrArg Prod.snd (E.clock p hp)
  have ht' := congrArg Prod.snd (L.clock q hq)
  have hz : (stripMap E.features p).2.2.1 = (stripMap L.features q).2.2.1 := by
    have hr := mem_ball_self (x := (0:Fibre)) C.fixed.radius_pos
    calc
      _ = B.readout ((stripMap E.features p).2,0) := (B.at_zero _ (E.features_mem _)).2.symm
      _ = C.fixed.readout (stripMap S.features p,0) := by
        rw [C.read]
        exact (exterior_read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hp hp' 0).symm
      _ = incl (S.tube.tube (p,0)) := S.readout_tube p hp _ hr
      _ = incl (T.tube.tube (q,0)) := congrArg (incl) ((tube_zero S p).trans
        (hcen.trans (tube_zero T q).symm))
      _ = C.fixed.readout (stripMap T.features q,0) := (T.readout_tube q hq _ hr).symm
      _ = B.readout ((stripMap L.features q).2,0) := by
        rw [C.read]
        exact exterior_read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c L hq hq' 0
      _ = _ := (B.at_zero _ (L.features_mem _)).2
  change fiberDerivative C.fixed.readout (stripMap E.features p,0) w =
    fiberDerivative C.fixed.readout (stripMap L.features q,0) v at he
  rw [C.read,exterior_derivative W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hp hp',
    exterior_derivative W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c L hq hq'] at he
  apply (incl).isSmoothEmbedding.isEmbedding.injective
  rw [← S.readout_tube p hp w hw,← T.readout_tube q hq v hv,C.read]
  exact (exterior_read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hp hp' w).trans
    ((hn _ _ _ _ (ht.trans (htt.trans ht'.symm)) hz he).trans
      (exterior_read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c L hq hq' v).symm)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
