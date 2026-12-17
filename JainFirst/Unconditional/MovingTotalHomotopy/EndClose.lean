module
public import JainFirst.Unconditional.MovingTotalHomotopy.Value
public import JainFirst.Unconditional.MovingEndFrames.Readout

public import JainFirst.Unconditional.MovingEndCoverage.CaptureTail
public import JainFirst.Unconditional.MovingEndCoverage.Mass

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The same corrected length and physical map on both signs of a finite breaking. -/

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

local instance readTailEndCloseLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance readTailEndCloseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance readTailEndCloseProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance readTailEndCloseJet : ProperSpace Jet := by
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


  {V : (ℝ × ℝ) → ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {J₀ : InteriorPhaseTest ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {side : Bool} {M : ℝ}
  (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ side M)



open JainFirst.Unconditional.MovingTotalHomotopy
local notation "tm" => EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q
local notation "mp" => EndTail.read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q

def EndTail.Realized (t : ℝ → ℝ) (Y : ℝ → C(Square,Target)) : Prop :=
  ∀ᶠ R in atTop, ∃ h : Q.start ≤ R, t R = tm R h ∧ Y R = mp R h

local notation "realized" => EndTail.Realized W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q

theorem EndTail.time_limit {t : ℝ → ℝ} {Y : ℝ → C(Square,Target)}
    (h : realized t Y) : Tendsto t atTop (𝓝 T₀) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h,Q.small ε hε] with L hL hε'
  obtain ⟨hl,ht,_⟩ := hL
  rw [ht,EndTail.length,Real.dist_eq,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (_root_.norm_snd_le _).trans_lt (hε' hl)

theorem EndTail.positive_length {t : ℝ → ℝ} {Y : ℝ → C(Square,Target)}
    (h : realized t Y) : ∀ᶠ R in atTop, 0 < t R := by
  filter_upwards [h] with L hL
  obtain ⟨hl,ht,_⟩ := hL
  rw [ht]
  exact Q.positive L hl

theorem EndTail.close (hδ : 0 ≤ δ) {t : ℝ → ℝ} {Y : ℝ → C(Square,Target)}
    (h : realized t Y) : Tendsto (fun L ↦ dist (Y L) (U L)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let B := X.bounds
  let p : Feature × (Fibre × ℝ) → Ambient :=
    fun q ↦ endPhysical W forward T₀ B (T₀+q.2.2,q.1,q.2.1)
  have hc : Continuous p := by
    exact (endPhysical_smooth W forward T₀ B).continuous.comp
      ((continuous_const.add continuous_snd.snd).prodMk (continuous_fst.prodMk continuous_snd.fst))
  obtain ⟨a,ha,hd⟩ := compact_readout ((isCompact_range B.clock.continuous).prod B.compact) hc
    (half_pos hε)
  obtain ⟨C,hC,hb⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Fibre) («I» := I) (M := Target) δ hδ
  filter_upwards [h,Q.small _ (lt_min ha (div_pos ha hC))] with L hL hs
  obtain ⟨hl,_,hY⟩ := hL
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,hY]
  let E := X.equation L (Q.start_le.trans hl)
  let x := Q.state L hl
  let S := relativeMovingTube W forward E.tube T₀ (T₀+x.2)
  have hx : x.1 ∈ E.tube.region := (Q.corrected L hl).1
  have hxS : x.1 ∈ S.region := by
    dsimp only [S]
    rw [relativeMovingTube_region]
    exact hx
  have hσ : T₀+x.2 ∈ Ioo (T₀-1) (T₀+1) := by
    obtain ⟨h₁,h₂⟩ : x.2 ∈ Ioo (-1 : ℝ) 1 := (Q.corrected L hl).2.1
    constructor <;> linarith
  obtain ⟨ha',hc'⟩ := lt_min_iff.mp (hs hl)
  have hnorm := (E.tube.fullBoundedValue.le_of_opNorm_le (hb E.planes E.tube) x.1).trans_lt
    ((lt_div_iff₀' hC).mp ((_root_.norm_fst_le x).trans_lt hc'))
  refine compact_bound hε fun z hz ↦ ?_
  have hball : E.tube.fullBoundedValue x.1 z ∈ ball (0:Fibre) B.radius := by
    rw [← E.radius,E.tube.fullBoundedValue_apply]
    exact E.tube.value_ball hx _
  have hv := (E.tube.fullBoundedValue x.1).norm_coe_le_norm z
  have hh := hd (stripMap E.features z) (E.toEndChart.features_range W forward j₀ j₁ K₀ T₀ δ _)
    (E.tube.fullBoundedValue x.1 z,x.2) (by
      rw [Prod.norm_def]
      exact max_lt (hv.trans_lt hnorm) ((_root_.norm_snd_le x).trans_lt ha'))
  have h₀ : T₀+0 ∈ Ioo (T₀-1) (T₀+1) := by constructor <;> linarith
  have hIso := JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry D
  dsimp only [p,Prod.fst_zero,Prod.snd_zero] at hh
  rw [E.toEndChart.physical W forward j₀ j₁ K₀ T₀ δ hσ hz hball,
    E.toEndChart.physical W forward j₀ j₁ K₀ T₀ δ h₀ hz (mem_ball_self B.radius_pos),hIso.dist_eq,add_zero] at hh
  have hz₀ : stripMap (U L) z = (relativeMovingTube W forward E.tube T₀ T₀).tube (z,0) := by
    let S₀' := relativeMovingTube W forward E.tube T₀ T₀
    have hm : S₀'.map 0 = U L :=
      (relativeMovingTube_map_reference W forward E.tube T₀ 0).trans E.centre
    exact (congrArg (fun m ↦ stripMap m z) hm.symm).trans
      ((S₀'.map_zero (stripParameter z.1,chordParameter z.2)).trans (S₀'.compactTube_pullback z 0))
  change dist (stripMap (S.map x.1) z) (stripMap (U L) z) < ε / 2
  rw [native_value S hxS hz,hz₀]
  exact hh

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
