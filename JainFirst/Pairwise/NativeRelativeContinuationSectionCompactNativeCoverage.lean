module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsNativeRecovery
public import Mathlib.Topology.ContinuousMap.Compact
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-!
# Native coverage in the same constructed compact relative chart

The original richer reference is selected before its section packet.  Its
retained geometry is attached to that exact packet, and the old variable-rate
inverse constructs a state in this same weighted completion.

The neighborhood is chosen before a native candidate and its individual
decay rate.  Candidates are actual smooth ContinuationStrip records.  Their
full end jets are the original endpoint inputs; the compact end-jet adapter
supplies these in all four original compact endpoint presentations.

This is native-to-weighted coverage, not reverse regularity of an arbitrary
completed zero.  No ellipticity follows from smooth embeddings alone, and
no completed recovery, inverse continuity, Fredholm or index theorem is
claimed here.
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
theorem CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_fixed_tracePlanes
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

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × HilbertParameters

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Ambient" => Dart Edge → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

omit [Fintype Edge] in
/-- One open parameter/map neighborhood controls the original ambient
difference, before choosing a candidate solution or an end rate. -/
theorem exists_compactReference_joint_neighborhood
    {Z : Type} [NormedAddCommGroup Z] (i : C(Target, Z))
    (p₀ : Parameter) (u : C(Square, Target)) {η : ℝ} (hη : 0 < η) :
    ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀, u) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ compactNeckNeighborhood p₀.1) ∧
      ∀ q v, (q, v) ∈ O → ∀ z : Point,
        ‖i (stripMap v z) - i (stripMap u z)‖ ≤ η := by
  let ambient : Parameter × C(Square, Target) → C(Square, Z) :=
    fun q ↦ i.comp q.2
  have hAmbient : Continuous ambient :=
    (ContinuousMap.continuous_postcomp i).comp continuous_snd
  let center : C(Square, Z) := i.comp u
  let O : Set (Parameter × C(Square, Target)) :=
    {q | q.1 ∈ compactNeckNeighborhood p₀.1 ∧ ‖ambient q - center‖ < η}
  have hNeckOpen : IsOpen {q : Parameter × C(Square, Target) |
      q.1 ∈ compactNeckNeighborhood p₀.1} := by
    change IsOpen {q : Parameter × C(Square, Target) |
      q.1.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)}
    exact isOpen_Ioo.preimage continuous_fst.fst
  have hOpen : IsOpen O :=
    hNeckOpen.inter (isOpen_lt (hAmbient.sub continuous_const).norm continuous_const)
  have hCenter : (p₀, u) ∈ O := by
    refine ⟨?_, ?_⟩
    · exact mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
    · change ‖center - center‖ < η
      simpa only [sub_self, norm_zero] using hη
  refine ⟨O, hOpen, hCenter, fun q hq ↦ hq.1, ?_⟩
  intro q v hq z
  change ‖(ambient (q, v) - center) (stripParameter z.1, chordParameter z.2)‖ ≤ η
  exact ((ambient (q, v) - center).norm_coe_le_norm _).trans hq.2.le

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}
  (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
  (H : FixedSphereProductReadoutGeometry P.reference)

include H in
/-- Every sufficiently close smooth native candidate with the original
full end jets is represented by a core zero in the original P.  The returned
state, bounded-value estimate and complete physical map all refer to P.
No raw geometry is inferred from an arbitrary packet: H is the geometry
retained by exists_retainedCompactSectionConstruction_with_geometry. -/
theorem RetainedCompactSectionConstruction.exists_joint_native_coverage
    (hIn : ContMDiffOn 𝓘(ℝ) Model ∞ (input ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hOut : ContMDiffOn 𝓘(ℝ) Model ∞ (output ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hEnd : ∀ q : Parameter, ∀ v : ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output,
      ContinuationStripFullEndJets v δ) :
    ∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀, u.map) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ compactNeckNeighborhood p₀.1) ∧
      ∀ q (v : ContinuationStrip
        (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output),
        (q, v.map) ∈ O →
        ∃ x ∈ P.reference.tube.region, x ∈ P.reference.tube.core ∧
          ‖P.reference.tube.fullBoundedValue x‖ < r ∧
          P.reference.tube.map x = v.map ∧ P.sectionMap (x, q) = 0 := by
  intro r hr
  obtain ⟨B, hB, hχ⟩ := H.physicalFeature_firstJetBound
  obtain ⟨η, hη, _, _, hRecovery⟩ :=
    H.physicalCompactTube.exists_nativeWeightedRecovery_fixed_tracePlanes
      H.ambientFrame u.atLower u.atUpper hB H.ambientFrame.matrix_smooth
      u.smooth hχ H.planes_eq_original P.reference.tube H.tube_compact_eq
      (min (r / 2) (P.reference.tube.radius / 2))
      (lt_min (half_pos hr) (half_pos P.reference.tube.radius_pos)) (min_le_right _ _)
  let iC : C(Target, Ambient) := ⟨incl, (incl).contMDiff.continuous⟩
  obtain ⟨O, hOpen, hCenter, hNeck, hSmall⟩ :=
    exists_compactReference_joint_neighborhood iC p₀ u.map hη
  obtain ⟨_, _, _, _, _, _, _, _, hCoreZero, _⟩ := P.nativeSection
  refine ⟨O, hOpen, hCenter, hNeck, ?_⟩
  intro q v hNear
  have hq : q ∈ compactNeckNeighborhood p₀.1 := hNeck (q, v.map) hNear
  have hSide (s : ℝ) :
      v.map (stripParameter s, chordParameter 0) ∈ range j₀ ∧
      v.map (stripParameter s, chordParameter 1) ∈ range j₁ := by
    have h₀ : chordParameter 0 = chordStart :=
      projIcc_of_mem zero_le_one chordStart.property
    have h₁ : chordParameter 1 = chordFinish :=
      projIcc_of_mem zero_le_one chordFinish.property
    rw [h₀, h₁]
    exact ⟨v.atLower (stripParameter s), v.atUpper (stripParameter s)⟩
  obtain ⟨rate, hRate, Cdec, Rdec, _, _, hDecay⟩ :=
    exists_sameChordContinuation_ambient_firstJetDecay u v
      (hEnd p₀ u) (hEnd q v) hIn hOut incl (incl).contMDiff
  obtain ⟨x, hx, ξ, hMap, hξ, hJet, hRead⟩ :=
    hRecovery v.map v.smooth hSide (fun z _ ↦ hSmall q v.map hNear z)
      ⟨rate, hRate, Cdec, Rdec, hDecay⟩
  have hVal : ‖P.reference.tube.fullBoundedValue x‖ ≤
      min (r / 2) (P.reference.tube.radius / 2) := by
    apply (BoundedContinuousFunction.norm_le
      (le_min (half_pos hr).le (half_pos P.reference.tube.radius_pos).le)).2
    intro w
    rw [P.reference.tube.fullBoundedValue_apply,
      P.reference.tube.value_smooth ξ x hξ hJet]
    exact (mem_ball_zero_iff.mp (hRead _ (closedStripValuePoint w).property).1).le
  have hCore : x ∈ P.reference.tube.core := by
    change x ∈ P.reference.tube.valueTube.region ∩ range (representedInclusion δ _)
    exact ⟨hx, ⟨⟨(ξ, x), hξ, hJet⟩, rfl⟩⟩
  have hBound : ‖P.reference.tube.fullBoundedValue x‖ < r :=
    hVal.trans_lt ((min_le_left _ _).trans_lt (by linarith : r / 2 < r))
  refine ⟨x, hx, hCore, hBound, hMap, ?_⟩
  apply (hCoreZero x hCore q hq).2
  intro z hz
  rw [hMap]
  exact v.equation z hz

end JainFirst.Pairwise.NativeRelativeContinuationSection
