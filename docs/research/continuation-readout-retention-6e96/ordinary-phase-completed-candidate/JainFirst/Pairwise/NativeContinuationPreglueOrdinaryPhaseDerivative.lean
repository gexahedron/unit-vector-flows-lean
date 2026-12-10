module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhaseObservation
public import JainFirst.Analysis.SmoothBoundedObservationIntegral
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical
import all Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Derivative of the unchanged original physical phase

UNCOMPILED RESEARCH CANDIDATE. Compact open-domain superposition supplies
the same Q observation and its derivative on the original weighted source.
Its continuity derives one reference-ball neighbourhood for the entire
fixed compact phase support. The original reference calibration then
identifies the actual nonlinear physical phase with that observation
only near zero, before differentiating through the bounded integration
map. Whole-region linearity is neither assumed nor concluded.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
  (mem_coefficientDomain_of_tube)
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance phaseDerivativeJetProper :
    ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × ((ℝ × ℝ) →L[ℝ] F))

variable {P : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ) (U : Set (RoundGraphSpatialFeature E))
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ) (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes
    (MixedStageCompatibleCoreMap.ofStrip G u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Dart E → Vec3) ρ))
  (hRecover : ∀ (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere),
    ‖sphereProductInclusion (Dart E) y -
      sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y -
        sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))
      ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
        sphereProductInclusion (Dart E) y -
          sphereProductInclusion (Dart E) ((MixedStageCompatibleCoreMap.ofStrip G u).map q))) = y)

variable {K : Floer.ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}



local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

include hρ hU hKU hQ hRecover in
/-- The original physical phase has its genuine completed-source
derivative at zero. The reference chart is unchanged, and its domain
contains all nearby physical maps on the whole compact test support.
The differential reads the actual reverse frame of the SAME recovered
field, on the original weight and bounded value reader. -/
theorem exists_originalPhysicalPhase_derivative_on_original_source
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (test : InteriorPhaseTest Fibre)
    (hPoint : ∀ w ∈ tsupport test.cutoff,
      stripMap centre (w - (shift, 0)) = stripMap u.map w)
    (Π : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
      (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞)
    (a₀ : ℝ) (e : Fibre ≃L[ℝ] Fibre) (r : ℝ) (hr : 0 < r)
    (hReference : ∀ w ∈ tsupport test.cutoff, ∀ v ∈ ball (0 : Fibre) r,
      (w - (a₀, 0), v) ∈ Π.source ∧
      Π (w - (a₀, 0), v) = (w - (a₀, 0), C.tube.tube (w, e v))) :
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift
      (fun q ↦ ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0))))
    ∃ L : StripW1p δ W.planes 4 →L[ℝ] ℝ,
      HasFDerivAt (fun x : StripW1p δ W.planes 4 ↦
        physicalPhase test Π a₀ e (shiftedPhysicalMap shift (W.tube.map x))) L 0 ∧
      physicalPhase test Π a₀ e (shiftedPhysicalMap shift (W.tube.map 0)) = 0 ∧
      (∀ᶠ x in 𝓝 (0 : StripW1p δ W.planes 4),
        shiftedPhysicalMap shift (W.tube.map x) ∈ physicalPhaseDomain test Π a₀) ∧
      ∀ x : StripW1p δ W.planes 4,
        L x = ∫ w in tsupport test.cutoff,
          test.cutoff w * test.covector
            (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
              (w - (shift, 0)) (W.tube.fullBoundedValue x (w - (shift, 0)))) ∂ν := by
  let S := tsupport test.cutoff
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 test.compact.isCompact
  let State := StripW1p δ W.planes 4
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift
    (fun q ↦ ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0))))
  have hStrip : S ⊆ Floer.closedStrip := by
    intro w hw
    have ht : w.2 ∈ Ioo (0 : ℝ) 1 := test.interior hw
    change w.2 ∈ Icc (0 : ℝ) 1
    exact Ioo_subset_Icc_self ht
  obtain ⟨Θ, DΘ, hDΘ, hΘ0, hNear, hDΘApply⟩ :=
    exists_originalPhase_compact_recovery_observation G φ axes u C ρ U Q
      hρ hU hKU hQ hRecover A W shift S test.compact.isCompact hStrip hPoint
  let transport : (S →ᵇ Fibre) →L[ℝ] (S →ᵇ Fibre) :=
    e.symm.toContinuousLinearMap.compLeftContinuousBounded S
  have hContinuous : ContinuousAt (fun x : State ↦ transport (Θ x)) 0 :=
    transport.continuous.continuousAt.comp hDΘ.continuousAt
  have hSmall : ∀ᶠ x in 𝓝 (0 : State), ‖transport (Θ x)‖ < r :=
    hContinuous.norm.eventually (isOpen_Iio.mem_nhds (by
      simpa only [hΘ0, map_zero, norm_zero] using hr))
  have hRegion : ∀ᶠ x in 𝓝 (0 : State), x ∈ W.tube.region :=
    W.tube.region_isOpen.mem_nhds W.tube.zero_mem_region
  have hRead : ∀ᶠ x in 𝓝 (0 : State), ∀ w : S,
      (w.val - (a₀, 0), shiftedPhysicalMap shift (W.tube.map x) w.val) ∈ Π.target ∧
      e (Π.symm (w.val - (a₀, 0),
        shiftedPhysicalMap shift (W.tube.map x) w.val)).2 = Θ x w := by
    filter_upwards [hNear, hSmall, hRegion] with x hx hsmall hregion
    intro w
    let z : Point := w.val - (shift, 0)
    let q : Square := (stripParameter w.val.1, chordParameter w.val.2)
    let v : Fibre := W.tube.fullBoundedValue x z
    let m : Pt := shiftedPhysicalMap shift (W.tube.map x) w.val
    have hz : z ∈ Floer.closedStrip := by
      have hw := hStrip w.property
      change w.val.2 ∈ Icc (0 : ℝ) 1 at hw
      change (w.val - (shift, 0)).2 ∈ Icc (0 : ℝ) 1
      simpa only [Prod.snd_sub, sub_zero] using hw
    have hvTube : v ∈ ball (0 : Fibre) W.tube.radius := by
      change W.tube.fullBoundedValue x z ∈ ball (0 : Fibre) W.tube.radius
      rw [W.tube.fullBoundedValue_apply]
      exact W.tube.value_ball hregion _
    have hvA : v ∈ ball (0 : Fibre) A.radius := by
      simpa only [W.tube_radius] using hvTube
    have hm : m = W.tube.tube (z, v) :=
      W.tube.stripMap_eq_tube_fullBoundedValue hregion hz
    have hJ : A.readout (stripMap W.features z, v) = ι m := by
      have h := W.readout_tube z hz v hvA
      have h' : A.readout (stripMap W.features z, v) = ι (W.tube.tube (z, v)) := by
        simpa only [cobordismFixedBoundary_sphereProductInclusion,
          SmoothEmbedding.coe_ofIsSmoothEmbedding] using h
      exact h'.trans (congrArg ι hm.symm)
    have hBase : (core u).map q = stripMap u.map w.val := rfl
    have hsmallQ : ‖ι m - ι ((core u).map q)‖ < ρ := by
      rw [hBase, ← hJ]
      exact (hx w).2
    have hRecovered := hRecover q m hsmallQ
    have hQValue : Θ x w =
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι m - ι ((core u).map q)) := by
      rw [(hx w).1]
      change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          A.readout (stripMap W.features z, v) - ι (stripMap u.map w.val)) =
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι m - ι ((core u).map q))
      rw [hJ, hBase]
    have hTube : C.tube.tube (w.val, Θ x w) = m := by
      calc
        C.tube.tube (w.val, Θ x w) =
            C.tube.compactTube ((stripParameter w.val.1, chordParameter w.val.2), Θ x w) :=
          (C.tube.compactTube_pullback w.val (Θ x w)).symm
        _ = mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
            (q, Θ x w) := by rw [C.compactTube_eq]
        _ = m := by rw [hQValue]; exact hRecovered.2
    have hRefBall : e.symm (Θ x w) ∈ ball (0 : Fibre) r := by
      apply mem_ball_zero_iff.mpr
      change ‖transport (Θ x) w‖ < r
      exact (BoundedContinuousFunction.norm_coe_le_norm (transport (Θ x)) w).trans_lt hsmall
    obtain ⟨hsource, hforward⟩ := hReference w.val w.property (e.symm (Θ x w)) hRefBall
    have hforward' : Π (w.val - (a₀, 0), e.symm (Θ x w)) =
        (w.val - (a₀, 0), m) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply, hTube] using hforward
    have hinverse : Π.symm (w.val - (a₀, 0), m) =
        (w.val - (a₀, 0), e.symm (Θ x w)) :=
      (congrArg (fun y : Point × Pt ↦ Π.symm y) hforward').symm.trans (Π.left_inv hsource)
    refine ⟨hforward' ▸ Π.map_source hsource, ?_⟩
    change e (Π.symm (w.val - (a₀, 0), m)).2 = Θ x w
    rw [hinverse]
    exact e.apply_symm_apply (Θ x w)
  let μ₀ : Measure Point := Measure.restrict ν S
  let _ : IsFiniteMeasure μ₀ :=
    isFiniteMeasure_restrict.2 test.compact.isCompact.measure_lt_top.ne
  let μ : Measure S := μ₀.comap Subtype.val
  let coefficient : S →ᵇ (Fibre →L[ℝ] ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨fun w ↦ test.cutoff w.val • test.covector,
      (test.smooth.continuous.comp continuous_subtype_val).smul continuous_const⟩
  let observation : (S →ᵇ Fibre) →L[ℝ] ℝ :=
    (boundedObservationIntegral μ).comp (BoundedContinuousFunction.applyCLM coefficient)
  have hObservation (f : S →ᵇ Fibre) :
      observation f = ∫ w : S, test.cutoff w.val * test.covector (f w) ∂μ := by
    change boundedObservationIntegral μ (BoundedContinuousFunction.applyCLM coefficient f) = _
    rw [boundedObservationIntegral_apply]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    change (test.cutoff w.val • test.covector) (f w) = _
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hIntegral (g : Point → ℝ) :
      (∫ w : S, g w.val ∂μ) = ∫ w in S, g w ∂ν := by
    have hSmeasurable : MeasurableSet S := (isClosed_tsupport test.cutoff).measurableSet
    calc
      (∫ w : S, g w.val ∂μ) = ∫ w in S, g w ∂μ₀ :=
        integral_subtype_comap (μ := μ₀) hSmeasurable g
      _ = ∫ w in S, g w ∂ν := by
        change (∫ w, g w ∂Measure.restrict (Measure.restrict ν S) S) =
          ∫ w, g w ∂Measure.restrict ν S
        exact congrArg (fun m : Measure Point ↦ ∫ w, g w ∂m)
          (Measure.restrict_restrict_of_subset (μ := ν) (Subset.rfl : S ⊆ S))
  let phase (x : State) :=
    physicalPhase test Π a₀ e (shiftedPhysicalMap shift (W.tube.map x))
  have hPhysical : ∀ᶠ x in 𝓝 (0 : State),
      shiftedPhysicalMap shift (W.tube.map x) ∈ physicalPhaseDomain test Π a₀ ∧
        phase x = observation (Θ x) := by
    filter_upwards [hRead] with x hx
    refine ⟨fun w hw ↦ (hx (⟨w, hw⟩ : S)).1, ?_⟩
    symm
    rw [hObservation]
    let density : Point → ℝ := fun w ↦ test.cutoff w *
      test.covector (e (Π.symm (w - (a₀, 0),
        shiftedPhysicalMap shift (W.tube.map x) w)).2)
    calc
      (∫ w : S, test.cutoff w.val * test.covector (Θ x w) ∂μ) =
          ∫ w : S, density w.val ∂μ := by
        apply integral_congr_ae
        apply ae_of_all
        intro w
        change test.cutoff w.val * test.covector (Θ x w) =
          test.cutoff w.val * test.covector
            (e (Π.symm (w.val - (a₀, 0), shiftedPhysicalMap shift (W.tube.map x) w.val)).2)
        rw [(hx w).2]
      _ = ∫ w in S, density w ∂ν := hIntegral density
      _ = phase x := rfl
  let L : State →L[ℝ] ℝ := observation.comp DΘ
  have hObservedD : HasFDerivAt (fun x : State ↦ observation (Θ x)) L 0 :=
    observation.hasFDerivAt.comp 0 hDΘ
  have hPhaseD : HasFDerivAt phase L 0 :=
    hObservedD.congr_of_eventuallyEq (hPhysical.mono (fun _ h ↦ h.2))
  have hAtZero :
      shiftedPhysicalMap shift (W.tube.map (0 : State)) ∈ physicalPhaseDomain test Π a₀ ∧
        phase 0 = observation (Θ 0) := mem_of_mem_nhds hPhysical
  have hPhaseZero : phase 0 = 0 := by
    rw [hAtZero.2, hΘ0, map_zero]
  refine ⟨L, hPhaseD, hPhaseZero, hPhysical.mono (fun _ h ↦ h.1), ?_⟩
  intro x
  change observation (DΘ x) = _
  rw [hObservation]
  let density : Point → ℝ := fun w ↦ test.cutoff w *
    test.covector (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
      (w - (shift, 0)) (W.tube.fullBoundedValue x (w - (shift, 0))))
  calc
    (∫ w : S, test.cutoff w.val * test.covector (DΘ x w) ∂μ) =
        ∫ w : S, density w.val ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      rw [hDΘApply x w]
      rfl
    _ = ∫ w in S, density w ∂ν := hIntegral density


/-- Compactness of the original phase support puts all of it inside
the literal negative ordinary collar after the original +R shift.
The common threshold is derived; no support equality is supplied. -/
theorem eventually_negative_originalPhase_support_exact
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {coordinates : ChordFlowCoordinates
      (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
      (form := sphereProductForm (Dart E))
      P G.vertexConstraint (edgeStage stage) i.val X}
    {w : ContinuationStrip K lower upper input i.val}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (test : InteriorPhaseTest Fibre) :
    ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ a ∈ tsupport test.cutoff,
      stripMap (negativeBreakingPreglue coordinates w u R) (a - (R, 0)) = stripMap u.map a := by
  obtain ⟨B₀, hB₀⟩ := test.compact.isCompact.exists_bound_of_continuousOn
    (continuous_fst.continuousOn :
      ContinuousOn (fun a : Point ↦ a.1) (tsupport test.cutoff))
  let B := max B₀ 0
  filter_upwards [eventually_ge_atTop (max 64 (2 * B + 4))] with R hLarge
  intro hR a ha
  have hBound : |a.1| ≤ B := by
    exact (by simpa only [Real.norm_eq_abs] using hB₀ a ha).trans (le_max_left B₀ 0)
  have hUpper : a.1 ≤ B := (le_abs_self a.1).trans hBound
  have hNeck : 2 * B + 4 ≤ R := (le_max_right 64 (2 * B + 4)).trans hLarge
  have hz : a - (R, 0) ∈ Floer.closedStrip := by
    have ht : a.2 ∈ Ioo (0 : ℝ) 1 := test.interior ha
    change (a - (R, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using Ioo_subset_Icc_self ht
  have hBeyond : (a - (R, 0)).1 ≤ -(R / 2) - 1 := by
    change a.1 - R ≤ -(R / 2) - 1
    linarith
  simpa only [sub_add_cancel] using (T.preglue_at.at_length R hR).beyond _ hz hBeyond

/-- The reflected compact support has the corresponding actual
positive collar equality at the unchanged ordinary source a. -/
theorem eventually_positive_originalPhase_support_exact
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {coordinates : ChordFlowCoordinates
      (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
      (form := sphereProductForm (Dart E))
      P G.vertexConstraint (edgeStage stage) o.val X}
    {w : ContinuationStrip K lower upper o.val output}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (test : InteriorPhaseTest Fibre) :
    ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ a ∈ tsupport test.cutoff,
      stripMap (positiveBreakingPreglue coordinates w u R) (a - (-R, 0)) = stripMap u.map a := by
  obtain ⟨B₀, hB₀⟩ := test.compact.isCompact.exists_bound_of_continuousOn
    (continuous_fst.continuousOn :
      ContinuousOn (fun a : Point ↦ a.1) (tsupport test.cutoff))
  let B := max B₀ 0
  filter_upwards [eventually_ge_atTop (max 64 (2 * B + 4))] with R hLarge
  intro hR a ha
  have hBound : |a.1| ≤ B := by
    exact (by simpa only [Real.norm_eq_abs] using hB₀ a ha).trans (le_max_left B₀ 0)
  have hLower : -B ≤ a.1 := (neg_le_neg hBound).trans (neg_abs_le a.1)
  have hNeck : 2 * B + 4 ≤ R := (le_max_right 64 (2 * B + 4)).trans hLarge
  have hz : a - (-R, 0) ∈ Floer.closedStrip := by
    have ht : a.2 ∈ Ioo (0 : ℝ) 1 := test.interior ha
    change (a - (-R, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using Ioo_subset_Icc_self ht
  have hBeyond : R / 2 + 1 ≤ (a - (-R, 0)).1 := by
    change R / 2 + 1 ≤ a.1 - -R
    linarith
  have hNeg : ((-R, 0) : Point) = -((R, 0) : Point) := by
    simp only [Prod.neg_mk, neg_zero]
  simpa only [hNeg, sub_neg_eq_add, add_sub_cancel_right] using
    (T.preglue_at.at_length R hR).beyond _ hz hBeyond

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
