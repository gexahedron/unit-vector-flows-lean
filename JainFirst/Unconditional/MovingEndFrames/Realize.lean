module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Realize the given compact tube on the reference moving strip at the prescribed radius. -/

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

local instance movingEndRealizeLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndRealizeFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndRealizeProper : ProperSpace (Point →L[ℝ] Feature) := by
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

theorem end_chart (B : EndBounds (D := D)) (P : C(Square, Target))
    (hδ : 0 ≤ δ)
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hP : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap P) S₀)
    (h₀ : ∀ q, P (q,chordStart) ∈ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀)
    (h₁ : ∀ q, P (q,chordFinish) ∈ range j₁)
    (Fr : CobordismFixedBoundaryAmbientFrame incl (sectionGaugePhysicalMap W forward T₀ 0 P))
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ (sectionGaugePhysicalMap W forward T₀ 0 P)
      Fr.matrix) (hrT : B.radius ≤ T.radius) (hReadout : T.smoothReadout = B.readout)
    (hMem : ∀ q, cobordismFixedBoundaryFeature incl (sectionGaugePhysicalMap W forward T₀ 0 P)
      Fr.matrix q ∈ B.frameSet)
    (hs : ContDiffOn ℝ ∞ (stripMap (endFeatures B.clock (sectionGaugePhysicalMap W forward T₀ 0 P)
      Fr)) S₀)
    (hclockEq : ∀ z ∈ S₀, endClock (stripMap (endFeatures B.clock
      (sectionGaugePhysicalMap W forward T₀ 0 P) Fr) z) =
      (continuationBoundedLength (|T₀|+2) z.1,z.2))
    (hj : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (endFeatures B.clock
      (sectionGaugePhysicalMap W forward T₀ 0 P) Fr)) S₀ z‖ ≤ B.jetBound) :
    ∃ C : EndChart W forward j₀ j₁ K₀ T₀ δ B P, C.frame = Fr := by
  let v := sectionGaugePhysicalMap W forward T₀ 0 P
  have hv := referencePullback_smooth W forward T₀ P hP
  have hv₀ (c : ChordInterval) : v (c, chordStart) ∈ range j₀ := by
    rw [hj₀ c]
    exact (sectionGaugePhysicalMap_lower_iff W forward T₀ 0 P c K₀).2 (h₀ c)
  have hv₁ (c : ChordInterval) : v (c, chordFinish) ∈ range j₁ := by
    change sectionGaugePhysicalMap W forward T₀ 0 P (c, chordFinish) ∈ range j₁
    rw [sectionGaugePhysicalMap_upper]
    exact h₁ c
  let r := B.radius
  have hr : 0 < r := B.radius_pos
  let χ := stripMap (endFeatures B.clock v Fr)
  let clock := endClock (D := D)
  let rawReadout := fun x : Feature × Fibre ↦ T.smoothReadout (x.1.2,x.2)
  let q := endReadout W forward T₀ T.smoothReadout
  obtain ⟨Raw, hCompact, hRad, hMap, _, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ v Fr.matrix Fr.frame
      Fr.matrix_eq hv₀ hv₁ hv Fr.matrix_smooth T r hr hrT δ hδ
  let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁
  let S := relativeMovingTube W forward Raw 0 T₀
  have hSrad : S.radius = r := hRad
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = incl (S.tube (z, x)) := by
    let a := (stripParameter z.1, chordParameter z.2)
    have hRaw : rawReadout (χ z, x) = incl (Raw.tube (z, x)) := by
      change T.smoothReadout (cobordismFixedBoundaryFeature incl v Fr.matrix a, x) = _
      rw [← T.exact_readout a x (ball_subset_ball (hRad.trans_le hrT) hx),
        ← hCompact, Raw.compactTube_pullback]
    change planarGaugeAmbientMotion W
      (relativeFiniteClock forward 0 (T₀, clock (χ z))) (rawReadout (χ z, x)) = _
    have hc : clock (χ z) = (continuationBoundedLength (|T₀|+2) z.1,z.2) := hclockEq z hz
    rw [hc, hRaw]
    have hclockRead : relativeFiniteClock forward 0
        (T₀, (continuationBoundedLength (|T₀| + 2) z.1, z.2)) =
        sectionGaugeClock forward 0 T₀ a := by
      rw [relativeFiniteClock_eq_sectionGaugeClock forward 0 T₀
        (show (continuationBoundedLength (|T₀| + 2) z.1, z.2) ∈ Floer.closedStrip from hz)]
      exact referenceClock_at_boundedLength forward T₀ z.1 (chordParameter z.2)
    rw [hclockRead, planarGaugeAmbientMotion_inclusion]
    rfl
  have hSmap : S.map 0 = P := by
    rw [relativeMovingTube_map, hMap]
    exact sectionGaugePhysicalMap_inverse W forward T₀ 0 P
  have hSEnds (b) (t : ChordInterval) :
      S.map b (chordStart, t) = P (chordStart,t) ∧ S.map b (chordFinish, t) = P (chordFinish,t) := by
    have he := relativeMovingTube_chords W forward Raw 0 T₀ b t
    have hvEnds := sectionGaugePhysicalMap_chords W forward T₀ 0 P t
    exact ⟨he.1.trans ((hEnds b t).1.trans hvEnds.1),he.2.trans ((hEnds b t).2.trans hvEnds.2)⟩
  have hSSides (b) (hb : b ∈ S.region) (s : ℝ) :
      S.map b (stripParameter s, chordStart) ∈
          cobordismFixedBoundaryLower (profile W forward T₀ (stripParameter s)) K₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁ := by
    obtain ⟨hlo, hup⟩ := hSides b hb s
    rw [hj₀ (stripParameter s)] at hlo
    refine ⟨(relativeMovingTube_lower_iff W forward Raw 0 T₀ b (stripParameter s) K₀).2 hlo, ?_⟩
    change (relativeMovingTube W forward Raw 0 T₀).map b (stripParameter s, chordFinish) ∈ range j₁
    rw [relativeMovingTube_upper]
    exact hup
  refine ⟨{
    frame := Fr
    lower := hv₀
    upper := hv₁
    compact := T
    radius_le := hrT
    readout := hReadout
    planes := planes
    planes_eq := rfl
    raw := Raw
    raw_compact := hCompact
    raw_zero := hMap
    tube := S
    reference := rfl
    radius := hSrad
    centre := hSmap
    ends := hSEnds
    sides := hSSides
    features := endFeatures B.clock v Fr
    features_eq := rfl
    features_mem := hMem
    features_smooth := hs
    jets := hj
    clock := hclockEq
    read := ?_ },rfl⟩
  rw [← hReadout]
  exact hRead

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
