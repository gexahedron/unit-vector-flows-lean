module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery
import all JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The actual ordinary cutoff on the original physical phase support

UNCOMPILED RESEARCH CANDIDATE. This is a caller attachment for the original
reference phase, not a new choice of reference tube or phase. The supplied
cutoff is exactly the guard times the off-centre finite readout from the
same initial recovery Q. On the compact phase support the original far
collar makes the ambient difference zero. Q's retained global zero
certificate then specializes the finite readout to the actual frame
comparison. No constant frame comparison is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

private theorem ordinaryRecoveryCoordinates_zero_of_ambient_zero
    {P : Floer.StripData (I := Iₛ) (M := Pt) (sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G P stage}
    (u : Floer.Strip P i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (Q : Features × Ambient → Fibre)
    (hZero : ∀ q : Square,
      Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0)
    (shift : ℝ) (err : Point → Ambient) (z : Point) (hErr : err z = 0) :
    ordinaryRecoveryCoordinates G φ axes u C Q shift err z = 0 := by
  change Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
    (z + (shift, 0)), err z) = 0
  rw [hErr]
  change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2), 0) = 0
  exact hZero _

variable {F X : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage}
  (u : Floer.Strip P i o) {δ : ℝ}
  {K : ContinuationData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane :
    ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

/-- The negative cutoff supplied by the same-Q construction has exactly
the frame value required by the original reference-phase column theorem.
The support radius is fixed before every later neck and actual cutoff.
The original Q is an input with its retained global zero certificate;
no weaker selected recovery is enriched or replaced. -/
theorem exists_negative_originalOrdinary_phasePatch
    (C : CompletedPhysicalSection G φ axes u δ)
    (Q : Features × Ambient → Fibre)
    (hZero : ∀ q : Square,
      Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0)
    {referencePlanes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := Pt) δ referencePlanes)
    (a₀ : ℝ) (D : OriginalReferencePhase u S a₀)
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper input i.val}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (R : ℝ), max 64 (2 * B + 4) ≤ R → ∀ hR : T.start ≤ R,
      let W := T.frames R hR
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W R ξ
      ∀ b : StripFibreMap (shiftedStripPlanes C.planes R) W.planes,
        b.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • M z) →
        ∀ q ∈ tsupport D.test.cutoff,
          b.toFun (q - (R, 0)) =
            (W.tube.frame 0 (q - (R, 0)) : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
              (C.tube.frame 0 q : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  obtain ⟨B, hB, hSupport⟩ := exists_phaseColumn_support_radius D.test
  refine ⟨B, hB, fun R hLarge hR b hb q hq ↦ ?_⟩
  let z : Point := q - (R, 0)
  have hShift : z + (R, 0) = q := sub_add_cancel q (R, 0)
  have hqOpen : q ∈ Floer.openStrip := D.test.interior hq
  have hzClosed : z ∈ Floer.closedStrip := by
    change q.2 ∈ Ioo (0 : ℝ) 1 at hqOpen
    change (q - (R, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using Ioo_subset_Icc_self hqOpen
  have hzSupport : |z.1 + R| ≤ B := by
    simpa only [z, Prod.fst_sub, sub_add_cancel] using hSupport q hq
  have hFar : z.1 ≤ -(R / 2) - 1 := by
    have h := (negative_phase_strict_ordinary_domain hLarge hzSupport).1
    linarith
  have hPlateau : max 64 (2 * B) ≤ R :=
    (max_le_max_left 64 (by linarith : 2 * B ≤ 2 * B + 4)).trans hLarge
  have hGuard : negativeOrdinaryGuard R z.1 = 1 :=
    (negative_phase_plateau hPlateau hzSupport).2.1
  have hErr : negativeOrdinaryAmbientDifference coordinates w u ι R z = 0 := by
    change ι (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z + (R, 0))) = 0
    rw [(T.preglue_at.at_length R hR).beyond z hzClosed hFar, sub_self]
  have hZeroAt := ordinaryRecoveryCoordinates_zero_of_ambient_zero
    G φ axes u C Q hZero R
      (negativeOrdinaryAmbientDifference coordinates w u ι R) z hErr
  have hReadout :
      ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) R
          (ordinaryRecoveryCoordinates G φ axes u C Q R
            (negativeOrdinaryAmbientDifference coordinates w u ι R)) z =
        ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) R z := by
    unfold ordinaryOffCentreToPreglueReadout ordinaryToPreglueReadout
    rw [hZeroAt]
  change b.toFun z = _
  rw [hb]
  change negativeOrdinaryGuard R z.1 •
    ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) R
      (ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)) z = _
  rw [hGuard, one_smul, hReadout]
  simpa only [hShift] using
    (negative_beyond_ordinary_readout_eq_frames G φ axes T C R hR hzClosed hFar).1

/-- The positive caller retains the literal -R ordinary shift. Its
reference tube, phase, same initial Q, original chart and actual preglue
are unchanged. This is the other exact hPatch attachment, not a
normalization claim for the final smoothly gauged phase column. -/
theorem exists_positive_originalOrdinary_phasePatch
    (C : CompletedPhysicalSection G φ axes u δ)
    (Q : Features × Ambient → Fibre)
    (hZero : ∀ q : Square,
      Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0)
    {referencePlanes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := Pt) δ referencePlanes)
    (a₀ : ℝ) (D : OriginalReferencePhase u S a₀)
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt)
      (form := sphereProductForm (Dart E)) P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper o.val output}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (R : ℝ), max 64 (2 * B + 4) ≤ R → ∀ hR : T.start ≤ R,
      let W := T.frames R hR
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (-R) ξ
      ∀ b : StripFibreMap (shiftedStripPlanes C.planes (-R)) W.planes,
        b.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • M z) →
        ∀ q ∈ tsupport D.test.cutoff,
          b.toFun (q - (-R, 0)) =
            (W.tube.frame 0 (q - (-R, 0)) : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
              (C.tube.frame 0 q : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  obtain ⟨B, hB, hSupport⟩ := exists_phaseColumn_support_radius D.test
  refine ⟨B, hB, fun R hLarge hR b hb q hq ↦ ?_⟩
  let z : Point := q - (-R, 0)
  have hShift : z + (-R, 0) = q := sub_add_cancel q (-R, 0)
  have hShiftSub : z - (R, 0) = q := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hShift
  have hqOpen : q ∈ Floer.openStrip := D.test.interior hq
  have hzClosed : z ∈ Floer.closedStrip := by
    change q.2 ∈ Ioo (0 : ℝ) 1 at hqOpen
    change (q - (-R, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using Ioo_subset_Icc_self hqOpen
  have hzSupport : |z.1 - R| ≤ B := by
    have hs : z.1 - R = q.1 := by
      have := congrArg Prod.fst hShiftSub
      simpa only [Prod.fst_sub] using this
    rw [hs]
    exact hSupport q hq
  have hFar : R / 2 + 1 ≤ z.1 :=
    (positive_phase_strict_ordinary_domain hLarge hzSupport).2.le
  have hPlateau : max 64 (2 * B) ≤ R :=
    (max_le_max_left 64 (by linarith : 2 * B ≤ 2 * B + 4)).trans hLarge
  have hGuard : positiveOrdinaryGuard R z.1 = 1 :=
    (positive_phase_plateau hPlateau hzSupport).2.1
  have hErr : positiveOrdinaryAmbientDifference coordinates w u ι R z = 0 := by
    change ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z - (R, 0))) = 0
    rw [(T.preglue_at.at_length R hR).beyond z hzClosed hFar, sub_self]
  have hZeroAt := ordinaryRecoveryCoordinates_zero_of_ambient_zero
    G φ axes u C Q hZero (-R)
      (positiveOrdinaryAmbientDifference coordinates w u ι R) z hErr
  have hReadout :
      ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) (-R)
          (ordinaryRecoveryCoordinates G φ axes u C Q (-R)
            (positiveOrdinaryAmbientDifference coordinates w u ι R)) z =
        ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z := by
    unfold ordinaryOffCentreToPreglueReadout ordinaryToPreglueReadout
    rw [hZeroAt]
  change b.toFun z = _
  rw [hb]
  change positiveOrdinaryGuard R z.1 •
    ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) (-R)
      (ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)) z = _
  rw [hGuard, one_smul, hReadout]
  simpa only [hShiftSub] using
    (positive_beyond_ordinary_readout_eq_frames G φ axes T C R hR hzClosed hFar).1

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
