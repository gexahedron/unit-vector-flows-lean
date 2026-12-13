module

public import JainFirst.Unconditional.MovingEndCoverage.Capture
public import JainFirst.Unconditional.MovingEndCoverage.Tail
public import JainFirst.Unconditional.MovingEndCoverage.Recenter

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Incoming members at their normalized necks. -/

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

local instance coveringCaptureTailLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coveringCaptureTailFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveringCaptureTailProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coveringCaptureTailJet : ProperSpace Jet := by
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

variable {f g : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {U : ℝ → C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {r : ℝ → ℝ} {X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c f g U r}


include hj₀ hδ in
theorem capture_tail (hω : form.IsNondegenerate)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (hn : FullFibreReadoutNatural X.bounds.readout)
    {L₀ L₁ : Set Target} {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y)
    (F H : BraneData I Target)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ F) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre) (hr : unit_response u (V.tube.frame V.state) J₀)
    (side : Bool) {k : ℝ} (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X (V.tube.frame V.state) J₀ side k)
    (he : ∀ᶠ R in atTop, ∀ t,
      U R (chordStart,t) = output t ∧ U R (chordFinish,t) = input t)
    (hp : ∀ᶠ R in atTop, ∀ z ∈ tsupport J₀.cutoff,
      (z-(breakingShift side R,0)).1 ∈ sourceTails (|T₀|+2) ∧
      stripMap u.map z = stripMap (U R) (z-(breakingShift side R,0)))
    (T : ℕ → ℝ) (hT : Tendsto T atTop (𝓝 T₀))
    (v : ∀ n, native (T n)) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (if side then atTop else atBot))
    (hread : CompactReading (fun n ↦ (v n).map) a u.map)
    (hjet : ∀ᶠ R in atTop, ∀ n, |T n-T₀| < 1 → MemLp (stripJet δ (fun z : Point ↦
      incl (stripMap (back (T n) (v n).map) z) - incl (stripMap (U R) z))) 4 ν)
    (hclose : ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) →
      Tendsto (fun n ↦ physicalTranslate (breakingShift side (R n))
        (physicalReadback (v n).map)) atTop (𝓝 (physicalReadback u.map)) →
      Tendsto (fun n ↦ dist (back (T n) (v n).map) (U (R n))) atTop (𝓝 0)) :
    ∀ B : ℝ, ∀ᶠ n in atTop, ∃ R ≥ B, ∃ h : Q.start ≤ R,
      EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h = T n ∧ EndTail.read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h = (v n).map := by
  obtain ⟨C⟩ := exists_end_coefficients W forward T₀ Kplus Kminus bplus bminus c hω X.bounds
  obtain ⟨L,hL,hE,hP⟩ := ((eventually_ge_atTop X.start).and (he.and hp)).exists
  let S := EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (X.equation L hL)
    hj₀ hδ input output hE
  obtain ⟨G,R,hG,hg,hR,heq,hz,ht⟩ := V.normalize_end S J₀ (breakingShift side L)
    (fun z h ↦ (hP z h).2) hr side (fun n ↦ (v n).map) a ha hread
  obtain ⟨d,hd,Hd⟩ := capture_nearby W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (X.equation L hL)
    hj₀ hδ input output hE hn u F H V J₀ (breakingShift side L) hP G hG hg hc₀ hc₁ Q.η_pos
  intro B
  have ht' := (tendsto_iff_dist_tendsto_zero.mp hT).eventually
    (gt_mem_nhds (lt_min zero_lt_one Q.η_pos))
  filter_upwards [hR.eventually (eventually_ge_atTop Q.start),hR.eventually (eventually_ge_atTop B),
    hR.eventually he,hR.eventually hp,ht',hz,(hclose R hR heq ht).eventually (gt_mem_nhds hd),
    hR.eventually hjet] with n hn' hb he' hp' ht' hz' hd' hj'
  refine ⟨R n,hb,hn',?_⟩
  rw [Real.dist_eq] at ht'
  exact Hd _ he' (breakingShift side (R n)) hp' ht' (v n) (hj' n (lt_min_iff.mp ht').1) hd' hz' (Q.corrected (R n) hn')


end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
