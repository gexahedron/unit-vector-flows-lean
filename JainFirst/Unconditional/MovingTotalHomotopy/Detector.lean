module
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
public import JainFirst.Unconditional.MovingTotalHomotopy.EndClose

public import JainFirst.Unconditional.MovingEndCoverage.CaptureTail
public import JainFirst.Unconditional.MovingEndCoverage.Mass

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The actual shifted strips have zero physical phase in one fixed reference chart. This phase isolates their values. -/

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

local instance readTailDetectorLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance readTailDetectorFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance readTailDetectorProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance readTailDetectorJet : ProperSpace Jet := by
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



open JainFirst.Unconditional.MovingTotalHomotopy
local notation "probe" side:max R:max v:max => physicalTranslate (breakingShift side R) (physicalReadback v)

include hj₀ hδ in
theorem tail_phase (hω : form.IsNondegenerate)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (hn : FullFibreReadoutNatural X.bounds.readout)
    {L₀ L₁ : Set Target} {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y)
    (F H : BraneData I Target)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ F) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre)
    (side : Bool) {k : ℝ} (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X (V.tube.frame V.state) J₀ side k)
    (he : ∀ᶠ R in atTop, ∀ t,
      U R (chordStart,t) = output t ∧ U R (chordFinish,t) = input t)
    (hp : ∀ᶠ R in atTop, ∀ z ∈ tsupport J₀.cutoff,
      (z-(breakingShift side R,0)).1 ∈ sourceTails (|T₀|+2) ∧
      stripMap u.map z = stripMap (U R) (z-(breakingShift side R,0)))
    {t : ℝ → ℝ} {Y : ℝ → C(Square,Target)}
    (h : EndTail.Realized W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q t Y) :
    ∃ (Φ : C(Point,Target) → ℝ) (d : ℝ), 0 < d ∧
      (∀ᶠ m in 𝓝 (physicalReadback u.map), ContinuousAt Φ m) ∧
      (∀ᶠ R in atTop, Φ (probe side R (Y R)) = 0) ∧
      (∀ᶠ R in atTop, ∀ {T : ℝ}, |T-T₀| < min 1 Q.η → ∀ v : native T,
        MemLp (stripJet δ (fun z : Point ↦
          incl (stripMap (back T v.map) z) - incl (stripMap (U R) z))) 4 ν →
        dist (back T v.map) (U R) < d → Φ (probe side R v.map) = 0 →
        t R = T ∧ Y R = v.map) := by
  obtain ⟨C⟩ := exists_end_coefficients W forward T₀ Kplus Kminus bplus bminus c hω X.bounds
  obtain ⟨L,hL,hE,hP⟩ := ((eventually_ge_atTop X.start).and (he.and hp)).exists
  let S := EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (X.equation L hL)
    hj₀ hδ input output hE
  obtain ⟨G,hG,hg⟩ := exists_augmentedTubeChart S.tube
  let b := breakingShift side L
  let ℓ := V.testField S J₀ b
  let Φ := variablePhase («I» := I) J₀.cutoff ℓ G b
  obtain ⟨d,hd,Hd⟩ := capture_nearby W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (X.equation L hL)
    hj₀ hδ input output hE hn u F H V J₀ b hP G hG hg hc₀ hc₁ Q.η_pos
  refine ⟨Φ,d,hd,?_,?_,?_⟩
  · have hcentre : ∀ z ∈ tsupport J₀.cutoff, S.tube.tube (z-(b,0),0) = stripMap u.map z :=
      fun z hz ↦ (tube_zero S _).trans (hP z hz).2.symm
    have hu := (variable_phase_centre S.tube J₀.cutoff J₀.interior ℓ G hG hg u b hcentre).1
    have ho := referenceDomain_isOpen («I» := I) J₀.cutoff J₀.compact G b
    have hcont := variablePhase_continuousOn («I» := I) J₀.cutoff J₀.smooth.continuous
      J₀.compact ℓ (V.testField_smooth S J₀ b).continuousOn G b
    filter_upwards [ho.mem_nhds hu] with m hm
    exact hcont.continuousAt (ho.mem_nhds hm)
  · obtain ⟨a,ha,Ha⟩ := phase_exact W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C (X.equation L hL)
      hj₀ hδ input output hE hn u F H V J₀ b hP G hG hg
    obtain ⟨B,hB,hb⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
      (E := Fibre) («I» := I) (M := Target) δ hδ
    filter_upwards [h,he,hp,Q.small _ (div_pos (lt_min ha C.fixed.radius_pos) hB)] with R hR he' hp' hs
    obtain ⟨hl,_,hY⟩ := hR
    let E := X.equation R (Q.start_le.trans hl)
    let s := Q.state R hl
    let M := EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C E
      hj₀ hδ input output he'
    obtain ⟨_,hσ,p₀,hp₀,_,hsol⟩ := Q.corrected R hl
    have hT : T₀+s.2 ∈ Ioo (T₀-1) (T₀+1) := by
      obtain ⟨h₁,h₂⟩ : s.2 ∈ Ioo (-1 : ℝ) 1 := hσ
      constructor <;> linarith
    have hn' := (M.tube.fullBoundedValue.le_of_opNorm_le (hb M.planes M.tube) s.1).trans_lt
      ((lt_div_iff₀' hB).mp ((_root_.norm_fst_le s).trans_lt (hs hl)))
    have hh : s.1 ∈ M.tube.region := by
      have hl' := (lt_min_iff.mp hn').2
      rw [M.tube.norm_fullBoundedValue,← M.tube_radius] at hl'
      exact hl'
    have hm : M.tube.map s.1 = back (T₀+s.2) (Y R) := by
      rw [hY,EndTail.read,relativeMovingTube_map,sectionGaugePhysicalMap_inverse]
      exact E.tube.shrink_map _ C.fixed.radius_pos (C.radius_le.trans_eq E.radius.symm) hh
    exact (Ha E he' (breakingShift side R) hp' hT (Y R) s.1 hh hm
      (lt_min_iff.mp hn').1).symm.trans ((hp₀ s.1).symm.trans hsol.1)
  filter_upwards [h,he,hp] with R hR he' hp' T hT v hj hnear hphase
  obtain ⟨hl,ht,hY⟩ := hR
  have hh := Hd _ he' (breakingShift side R) hp' hT v hj hnear hphase (Q.corrected R hl)
  exact ⟨ht.trans hh.1,hY.trans hh.2⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
