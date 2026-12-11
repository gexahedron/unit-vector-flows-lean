module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTopology
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsNativeRecovery
public import Mathlib.Topology.ContinuousMap.Compact
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-!
# Research draft: native coverage in the original moving weighted tube

Outside the active implementation manifest; no compilation or exhaustive
acceptance is claimed. The original raw frame, trace-plane equality, tube,
completed state, weight, whole chords and full G/F/Ψ/L attachment are retained.
The gauges to neck zero are spatial pullbacks only.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]


variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

variable [I.Boundaryless]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

/-- Transport only the displayed trace-plane equality in the existing
inverse theorem. The returned regional state belongs to the original S,
without choosing or identifying a second completion. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_variableRate_of_tracePlanes_eq
    (F : CobordismFixedBoundaryAmbientFrame i center)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center F.matrix)
    (h₀ : ∀ s, center (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, center (s,chordFinish) ∈ range j₁)
    {δ A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA : ContDiffOn ℝ ∞ (fun w : Point ↦ F.matrix (q w)) Floer.closedStrip)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap center) Floer.closedStrip)
    (hχ : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ cobordismFixedBoundaryFeature i center F.matrix (q w))
        Floer.closedStrip z‖ ≤ A₀)
    {planes : Bool → ℝ → Submodule ℝ E}
    (hPlanes : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ center F.frame h₀ h₁)
    (S : SpatialStripTube I (M := M) δ planes)
    (hTube : S.compactTube = T.tube)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hrS : r₀ ≤ S.radius / 2) :
    ∃ η > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (u : C(Square, M)),
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) Floer.closedStrip →
      (∀ s : ℝ, u (q (s,0)) ∈ range j₀ ∧ u (q (s,1)) ∈ range j₁) →
      let b : Point → W := fun z ↦ i (u (q z)) - i (center (q z))
      (∀ z ∈ Floer.closedStrip, ‖b z‖ ≤ η) →
      (∃ rate > δ, ∃ C R : ℝ, ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
        ‖b z‖ + ‖fderivWithin ℝ b Floer.closedStrip z‖ ≤ C * Real.exp (-(rate * |z.1|))) →
      ∃ s ∈ S.region, ∃ ξ : Point → E, S.map s = u ∧
        ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
        ((s.val : Point → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) ∧
        (∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : E) r₀ ∧
          ‖ξ z‖ + ‖fderivWithin ℝ ξ Floer.closedStrip z‖ ≤
            K * (‖b z‖ + ‖fderivWithin ℝ b Floer.closedStrip z‖)) := by
  subst planes
  exact T.exists_nativeWeightedRecovery_variableRate F h₀ h₁ hA₀ hA hu hχ
    S hTube r₀ hr₀ hrS

end JainFirst.Pairwise

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open Filter JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationSection
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)

/-- Every nearby absolute clock and the identity-neck clock have the same
literal tails. This applies to T → 0, without assuming zero is near T₀. -/
theorem sectionGaugeClock_to_zero_local_tails (forward : Bool) (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2)) (t : ChordInterval) :
    sectionGaugeClock forward T 0 (stripParameter s, t) = 0 := by
  rw [sectionGaugeClock, compactClock_zero,
    moving_compactClock_local_tails forward T₀ hT hs, sub_self, mul_zero]

variable {D : Type} [Fintype D]
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)

/-- The raw pullback is identical to its original physical map as a germ
in all finite source coordinates beyond a locally common cutoff. -/
theorem sectionGaugePhysicalMap_to_zero_eventually_identity
    (T₀ : ℝ) {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (v : C(Square, Target)) (z : Point) (hfar : |T₀| + 3 ≤ |z.1|) :
    stripMap (sectionGaugePhysicalMap W forward T 0 v) =ᶠ[𝓝 z] stripMap v := by
  have hN : {w : Point | |T₀| + 2 < |w.1|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
      (by change |T₀| + 2 < |z.1|; linarith)
  filter_upwards [hN] with w hw
  change planarGaugeMotion W
    (sectionGaugeClock forward T 0 (stripParameter w.1, chordParameter w.2))
    (stripMap v w) = stripMap v w
  rw [sectionGaugeClock_to_zero_local_tails forward T₀ hT
    (mem_sourceTails_of_le_abs (le_of_lt hw)), planarGaugeMotion_zero]

/-- One open set in the original parameter × compact-open map topology
controls the raw ambient difference. No weighted coordinate is input. -/
theorem exists_referencePullback_joint_neighborhood
    {Z : Type} [NormedAddCommGroup Z] (i : C(Target, Z))
    (p₀ : Parameter) (u : C(Square, Target)) {η : ℝ} (hη : 0 < η) :
    ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀, u) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ movingNeckNeighborhood p₀.1) ∧
      ∀ q v, (q, v) ∈ O → ∀ z : Point,
        ‖i (stripMap (sectionGaugePhysicalMap W forward q.1 0 v) z) -
          i (stripMap (sectionGaugePhysicalMap W forward p₀.1 0 u) z)‖ ≤ η := by
  let pull : Parameter × C(Square, Target) → C(Square, Target) :=
    fun q ↦ sectionGaugePhysicalMap W forward q.1.1 0 q.2
  have hpull : Continuous pull :=
    (continuous_sectionGaugePhysicalMap_joint W forward).comp
      ((continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd)
  let rawAmbient : Parameter × C(Square, Target) → C(Square, Z) :=
    fun q ↦ i.comp (pull q)
  have hambient : Continuous rawAmbient :=
    (ContinuousMap.continuous_postcomp i).comp hpull
  let rawCenter : C(Square, Z) := i.comp (sectionGaugePhysicalMap W forward p₀.1 0 u)
  let O : Set (Parameter × C(Square, Target)) :=
    {q | q.1 ∈ movingNeckNeighborhood p₀.1 ∧ ‖rawAmbient q - rawCenter‖ < η}
  have hONeck : IsOpen {q : Parameter × C(Square, Target) |
      q.1 ∈ movingNeckNeighborhood p₀.1} := by
    change IsOpen {q : Parameter × C(Square, Target) |
      q.1.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)}
    exact isOpen_Ioo.preimage continuous_fst.fst
  have hOpen : IsOpen O :=
    hONeck.inter (isOpen_lt (hambient.sub continuous_const).norm continuous_const)
  have hCenter : (p₀, u) ∈ O := by
    refine ⟨?_, ?_⟩
    · change p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)
      constructor <;> linarith
    · change ‖rawCenter - rawCenter‖ < η
      simpa only [sub_self, norm_zero] using hη
  refine ⟨O, hOpen, hCenter, fun q hq ↦ hq.1, ?_⟩
  intro q v hq z
  change ‖(rawAmbient (q, v) - rawCenter)
    (stripParameter z.1, chordParameter z.2)‖ ≤ η
  exact ((rawAmbient (q, v) - rawCenter).norm_coe_le_norm _).trans hq.2.le

end JainFirst.Pairwise.NativeRelativeContinuationMoving

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingCoverageTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingCoverageTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
  (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
  (bplus bminus : Λ) (p₀ : Parameter)
  {input output : HamiltonianChord Datum
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge hRef Up hUp WB a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {δ : ℝ}
  (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
  {Ψ : StripW1p δ C.planes 4 × Parameter → StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  {L : StripW1p δ C.planes 4 →L[ℝ] StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  (A : RetainedMovingSectionCoefficients hQ W s p b Kplus Kminus bplus bminus p₀ u C Ψ L)

/-- Every sufficiently close actual native strip is a zero in the same
original completed chart. The neighbourhood is open jointly in the original
family parameter and compact-open physical-map topology; it is selected
before the candidate and before its individual decay rate. The returned
state, its core witness, value bound and full map all belong to C itself. -/
theorem RetainedMovingSectionCoefficients.exists_joint_native_coverage
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    ∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀, u.map) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ movingNeckNeighborhood p₀.1) ∧
      ∀ q (v : ContinuationStrip
        (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
        (lowerTrack G edge hRef Up hUp WB a forward q.1)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        (q, v.map) ∈ O →
        ∃ x ∈ C.tube.region, x ∈ C.tube.core ∧
          ‖C.tube.fullBoundedValue x‖ < r ∧
          (relativeMovingTube WB forward C.tube p₀.1 q.1).map x = v.map ∧
          Ψ (x, q) = 0 := by
  intro r hr
  let j₀ := lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  let j₁ := upperEmbedding edge hR s
  let rawU := sectionGaugePhysicalMap WB forward p₀.1 0 u.map
  have hRawSmooth := referencePullback_smooth WB forward p₀.1 u.map u.smooth
  obtain ⟨B, hB, hχ⟩ := C.referenceFeature_firstJetBound
  obtain ⟨η, hη, _, _, hRecovery⟩ :=
    C.referenceCompactTube.exists_nativeWeightedRecovery_variableRate_of_tracePlanes_eq
      C.referenceFrame C.referenceLower C.referenceUpper hB
      C.referenceFrame.matrix_smooth hRawSmooth hχ C.planes_eq_reference
      C.rawTube C.raw_compactTube (min (r / 2) (C.rawTube.radius / 2))
      (lt_min (half_pos hr) (half_pos C.rawTube.radius_pos)) (min_le_right _ _)
  let iC : C(Target, Ambient) := ⟨incl, (incl).contMDiff.continuous⟩
  obtain ⟨O, hOpen, hCenter, hNeck, hSmall⟩ :=
    exists_referencePullback_joint_neighborhood WB forward iC p₀ u.map hη
  have hlo (c : ChordInterval) :
      range j₀ = cobordismFixedBoundaryLower (profile WB forward 0 c) K₀ := by
    dsimp only [j₀]
    rw [lowerEmbedding_range]
    have hprofile : profile WB forward 0 chordStart = profile WB forward 0 c := by
      simp only [profile, compactClock_zero]
    rw [hprofile, originalMovedLower]
  have hEnd := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus p₀.1 p₀.2 u
  refine ⟨O, hOpen, hCenter, hNeck, ?_⟩
  intro q v hNear
  have hq : q ∈ movingNeckNeighborhood p₀.1 := hNeck (q, v.map) hNear
  have hT : q.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1) := hq
  have hT₀ : p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1) := by
    constructor <;> linarith
  let rawV := sectionGaugePhysicalMap WB forward q.1 0 v.map
  have hvSmooth := referencePullback_smooth WB forward q.1 v.map v.smooth
  have hSide (a : ℝ) :
      rawV (stripParameter a, chordParameter 0) ∈ range j₀ ∧
        rawV (stripParameter a, chordParameter 1) ∈ range j₁ := by
    have h₀ : chordParameter 0 = chordStart :=
      projIcc_of_mem zero_le_one chordStart.property
    have h₁ : chordParameter 1 = chordFinish :=
      projIcc_of_mem zero_le_one chordFinish.property
    rw [h₀, h₁]
    refine ⟨?_, ?_⟩
    · rw [hlo (stripParameter a)]
      exact (sectionGaugePhysicalMap_lower_iff WB forward q.1 0 v.map
        (stripParameter a) K₀).2 (v.atLower (stripParameter a))
    · change sectionGaugePhysicalMap WB forward q.1 0 v.map
        (stripParameter a, chordFinish) ∈ range j₁
      rw [sectionGaugePhysicalMap_upper]
      exact v.atUpper (stripParameter a)
  have hvEnd := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus q.1 q.2 v
  obtain ⟨rate, hRate, Cdec, Rdec, _, _, hDecay⟩ :=
    exists_sameChordContinuation_ambient_firstJetDecay u v hEnd hvEnd
      input.property.2.2.1 output.property.2.2.1 incl (incl).contMDiff
  let e : Point → Ambient := fun z ↦ incl (stripMap v.map z) - incl (stripMap u.map z)
  let rawE : Point → Ambient := fun z ↦ incl (stripMap rawV z) - incl (stripMap rawU z)
  have hRawDecay : ∀ z ∈ Floer.closedStrip, max Rdec (|p₀.1| + 3) ≤ |z.1| →
      ‖rawE z‖ + ‖fderivWithin ℝ rawE Floer.closedStrip z‖ ≤
        Cdec * Real.exp (-(rate * |z.1|)) := by
    intro z hz hfar
    have hAt : |p₀.1| + 3 ≤ |z.1| := (le_max_right _ _).trans hfar
    have hvTail := sectionGaugePhysicalMap_to_zero_eventually_identity
      WB forward p₀.1 hT v.map z hAt
    have huTail := sectionGaugePhysicalMap_to_zero_eventually_identity
      WB forward p₀.1 hT₀ u.map z hAt
    have hEq : rawE =ᶠ[𝓝 z] e := by
      filter_upwards [hvTail, huTail] with w hvw huw
      change incl (stripMap (sectionGaugePhysicalMap WB forward q.1 0 v.map) w) -
          incl (stripMap (sectionGaugePhysicalMap WB forward p₀.1 0 u.map) w) =
        incl (stripMap v.map w) - incl (stripMap u.map w)
      rw [hvw, huw]
    have hD := hEq.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := Floer.closedStrip)
    rw [hEq.self_of_nhds, hD]
    exact hDecay z hz ((le_max_left _ _).trans hfar)
  obtain ⟨x, hx, ξ, hRawMap, hξ, hJet, hRead⟩ :=
    hRecovery rawV hvSmooth hSide (fun z _ ↦ hSmall q v.map hNear z)
      ⟨rate, hRate, Cdec, max Rdec (|p₀.1| + 3), hRawDecay⟩
  have hVal : ‖C.rawTube.fullBoundedValue x‖ ≤ min (r / 2) (C.rawTube.radius / 2) := by
    apply (BoundedContinuousFunction.norm_le
      (le_min (half_pos hr).le (half_pos C.rawTube.radius_pos).le)).2
    intro w
    rw [C.rawTube.fullBoundedValue_apply, C.rawTube.value_smooth ξ x hξ hJet]
    exact (mem_ball_zero_iff.mp (hRead _ (closedStripValuePoint w).property).1).le
  have hRawCore : x ∈ C.rawTube.core := by
    change x ∈ C.rawTube.valueTube.region ∩ range (representedInclusion δ _)
    exact ⟨hx, ⟨⟨(ξ, x), hξ, hJet⟩, rfl⟩⟩
  have hRegion : x ∈ C.tube.region := by
    rw [C.tube_eq_relative_raw, relativeMovingTube_region]
    exact hx
  have hCore : x ∈ C.tube.core := by
    rw [C.tube_eq_relative_raw, relativeMovingTube_core]
    exact hRawCore
  have hV : ‖C.tube.fullBoundedValue x‖ < r := by
    rw [C.tube_eq_relative_raw, relativeMovingTube_fullBoundedValue]
    exact hVal.trans_lt ((min_le_left _ _).trans_lt (by linarith : r / 2 < r))
  have hMap : (relativeMovingTube WB forward C.tube p₀.1 q.1).map x = v.map := by
    rw [relativeMovingTube_map, C.tube_eq_relative_raw, relativeMovingTube_map,
      sectionGaugePhysicalMap_comp, hRawMap]
    exact sectionGaugePhysicalMap_inverse WB forward q.1 0 v.map
  refine ⟨x, hRegion, hCore, hV, hMap, ?_⟩
  apply (RetainedMovingSectionCoefficients.core_zero_iff_nativeEquation
    hQ W s p b Kplus Kminus bplus bminus p₀ u C A hCore q hq).2
  intro z hz
  rw [hMap]
  exact v.equation z hz

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
