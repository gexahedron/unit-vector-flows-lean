module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionData
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground

/-!
# A finite continuation readout on the original certified regular tube

The certified cylindrical section already retains a compact tube, its
physical frame and the bounded first jet of its actual finite features.
This file appends the bounded longitudinal clock needed by a relative
continuation family.  It constructs its coefficient neighborhood on the
same supplied `C.S`; no second spatial tube, weight or endpoint is chosen.

The new positive radius is a neighborhood restriction inside the original
completed state space.  The original `C.S.radius`, tube, frame, completed
section and certified derivative are not altered.  The open ambient domain
is supplied independently, so the construction also applies to the
shear-invariant full sphere-product domain used by the moving family.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "ClockFeatures" => (ℝ × Features)
local notation "ClockJets" => (ClockFeatures × (Point →L[ℝ] ClockFeatures))

local instance : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional

local instance : NormedAddCommGroup (CobordismFixedBoundarySpatialJets E W) := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

local instance : NormedSpace ℝ (CobordismFixedBoundarySpatialJets E W) := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Appending a source clock does not change the original finite vertical
readout at any feature or displacement. -/
def certifiedReferenceFiniteReadout
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix)
    (p : ClockFeatures × E) : W :=
  T.smoothReadout (p.1.2, p.2)

/-- The source point read from the appended clock and the original physical
time coordinate. -/
def certifiedReferenceSourceClock (p : ClockFeatures) : Point := (p.1, p.2.1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem contDiff_certifiedReferenceFiniteReadout :
    ContDiff ℝ ∞ (certifiedReferenceFiniteReadout T) :=
  T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem contDiff_certifiedReferenceSourceClock :
    ContDiff ℝ ∞ (certifiedReferenceSourceClock (E := E) (W := W)) :=
  contDiff_fst.prodMk contDiff_snd.fst

/-- The original certified background supplies the required physical first
jet bound without any new asymptotic or regularity assumption. -/
theorem certifiedReference_physicalFeature_firstJetBound
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (z : Point) (hz : z ∈ closedStrip) :
    ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix)
      closedStrip z‖ ≤ ‖C.background‖ := by
  have h := (norm_snd_le (C.background z)).trans (C.background.norm_coe_le_norm z)
  rw [C.background_exact z hz] at h
  exact h

/-- Finite data for a continuation chart based on the exact supplied
certified tube.  `radius` restricts the coefficient neighborhood, while
the underlying spatial tube remains `C.S` throughout the record. -/
structure CertifiedReferenceReadout
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (R : ℝ) (O : Set W) where
  compactFeature : C(Square, ClockFeatures)
  originalFeature : ∀ a, (compactFeature a).2 =
    cobordismFixedBoundaryFeature i u₀ F.matrix a
  feature_smooth : ContDiffOn ℝ ∞ (stripMap compactFeature) closedStrip
  clock_eq : ∀ z ∈ closedStrip,
    certifiedReferenceSourceClock (stripMap compactFeature z) =
      (continuationBoundedLength R z.1, z.2)
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_original : radius ≤ C.S.radius
  radius_le_compact : radius ≤ T.radius
  readout_eq : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) radius,
    certifiedReferenceFiniteReadout T (stripMap compactFeature z, x) =
      i (C.S.tube (z, x))
  background : Point →ᵇ ClockJets
  backgroundDomain : Set ClockJets
  backgroundDomain_open : IsOpen backgroundDomain
  background_mem : background ∈ boundedCompositionDomain backgroundDomain
  background_jet : ∀ z ∈ closedStrip,
    background z = (stripMap compactFeature z,
      fderivWithin ℝ (stripMap compactFeature) closedStrip z)
  coefficientDomain : backgroundDomain ×ˢ ball (0 : E) radius ⊆
    domain (certifiedReferenceFiniteReadout T) O

/-- Construct the finite reference attachment from the original certified
section.  The only radius choice is a local neighborhood of zero in its
existing weighted completion. -/
theorem exists_certifiedReferenceReadout
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (R : ℝ) (hR : 0 ≤ R) {O : Set W}
    (hO : IsOpen O) (hiO : range i ⊆ O) :
    Nonempty (CertifiedReferenceReadout C R O) := by
  have hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip := by
    rw [← C.centre]
    exact C.S.map_smooth_on_core C.S.zero_mem_core
  obtain ⟨l, hl, _, _⟩ := exists_continuationBoundedLength_compactification hR
  let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  let base : C(Square, Features) := cobordismFixedBoundaryFeature i u₀ F.matrix
  let compactFeature : C(Square, ClockFeatures) := ℓ.prodMk base
  have hℓ : stripMap ℓ = fun z : Point ↦ continuationBoundedLength R z.1 :=
    funext fun z ↦ hl z.1
  have hℓs : ContDiffOn ℝ ∞ (stripMap ℓ) closedStrip := by
    rw [hℓ]
    exact ((contDiff_continuationBoundedLength R).comp contDiff_fst).contDiffOn
  have hbase : ContDiffOn ℝ ∞ (stripMap base) closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu
  have hfeature : ContDiffOn ℝ ∞ (stripMap compactFeature) closedStrip :=
    hℓs.prodMk hbase
  obtain ⟨BL, hBL, hL⟩ :
      ∃ B ≥ 0, ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (fun w : Point ↦ continuationBoundedLength R w.1)
          closedStrip z‖ ≤ B := by
    apply NativeCylindricalSelectedComparison.exists_continuationClock_firstJetBound_of_affineTails _
      ((contDiff_continuationBoundedLength R).comp contDiff_fst).contDiffOn
        (-(R + 1)) (R + 1) (-(R + 1)) 0 (R + 1) 0
    · intro z _ h
      simpa only [Function.comp_apply, zero_mul, add_zero] using
        continuationBoundedLength_left_const hR h
    · intro z _ h
      simpa only [Function.comp_apply, zero_mul, add_zero] using
        continuationBoundedLength_right_const hR h
  have hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap base) closedStrip z‖ ≤ ‖C.background‖ :=
    certifiedReference_physicalFeature_firstJetBound C
  obtain ⟨B, _, hjet⟩ := exists_nativeContinuation_prodMk_firstJetBound ℓ base
    hℓs hbase hBL (norm_nonneg _) (by rwa [hℓ]) hB
  have hReadSmooth : ContDiff ℝ ∞ (certifiedReferenceFiniteReadout T) :=
    contDiff_certifiedReferenceFiniteReadout
  have hCenter (a : Square) :
      Injective (vertical (certifiedReferenceFiniteReadout T) (compactFeature a, 0)) ∧
        certifiedReferenceFiniteReadout T (compactFeature a, 0) ∈ O := by
    let f := cobordismFixedBoundaryFeature i u₀ F.matrix a
    have hV : vertical (certifiedReferenceFiniteReadout T) (compactFeature a, 0) =
        fiberDerivative T.smoothReadout (f, 0) := by
      have hQ := hasFDerivAt_fiberDerivative (certifiedReferenceFiniteReadout T)
        (hReadSmooth.differentiable (by simp) (compactFeature a, 0))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout
        (T.readout_smooth.differentiable (by simp) (f, 0))
      simpa only [vertical, fiberDerivative] using hQ.unique hT
    refine ⟨hV.symm ▸ T.readout_deriv_injective a 0 (mem_ball_self T.radius_pos), ?_⟩
    change T.smoothReadout (f, 0) ∈ O
    rw [← T.exact_readout a 0 (mem_ball_self T.radius_pos)]
    exact hiO (mem_range_self _)
  obtain ⟨bg, U, r, hU, hr, hrBoth, hbg, hBg, hDomain⟩ :=
    exists_nativeContinuationCoefficientRadius compactFeature hfeature hjet
      (certifiedReferenceFiniteReadout T) hReadSmooth hO
      (lt_min C.S.radius_pos T.radius_pos) hCenter
  have hrS : r ≤ C.S.radius := hrBoth.trans (min_le_left _ _)
  have hrT : r ≤ T.radius := hrBoth.trans (min_le_right _ _)
  refine ⟨{
    compactFeature := compactFeature
    originalFeature := fun _ ↦ rfl
    feature_smooth := hfeature
    clock_eq := ?_
    radius := r
    radius_pos := hr
    radius_le_original := hrS
    radius_le_compact := hrT
    readout_eq := ?_
    background := bg
    backgroundDomain := U
    backgroundDomain_open := hU
    background_mem := hBg
    background_jet := hbg
    coefficientDomain := hDomain
  }⟩
  · intro z hz
    exact Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  · intro z _ x hx
    let a := (stripParameter z.1, chordParameter z.2)
    change T.smoothReadout (cobordismFixedBoundaryFeature i u₀ F.matrix a, x) = _
    rw [← T.exact_readout a x (ball_subset_ball hrT hx), ← C.compactTube_eq,
      C.S.compactTube_pullback]

end JainFirst.Unconditional.RelativeIdentityRegularity
