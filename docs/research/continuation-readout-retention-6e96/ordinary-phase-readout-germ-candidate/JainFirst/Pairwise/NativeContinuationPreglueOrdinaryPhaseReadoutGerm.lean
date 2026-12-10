module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.StripDomain

/-!
# The original physical phase reads the same nonlinear recovery germ

UNCOMPILED RESEARCH CANDIDATE. The reference phase chart is retained.
At a genuine ordinary collar point, the original canonical recovery
vanishes at zero and its fibre derivative is the actual reverse readout.
The original reference inverse agrees with that nonlinear transition
on a neighborhood, so its derivative cancels the actual variable
forward readout. No constant-frame plateau or full preglue-ball
coordinate identity is assumed.

The finite fibre-germ statement is separate from differentiating the
compact observation integral on the completed source.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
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

local instance phaseReadoutJetProper :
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

private theorem phaseReadout_ordinaryTube_zero (w : Point) :
    C.tube.tube (w, 0) = stripMap u.map w := by
  calc
    C.tube.tube (w, 0) = C.tube.compactTube
        ((stripParameter w.1, chordParameter w.2), 0) :=
      (C.tube.compactTube_pullback w 0).symm
    _ = (core u).map (stripParameter w.1, chordParameter w.2) := by
      rw [C.compactTube_eq, mixedStageCompatibleCoreSpatialCompactTube_zero]
    _ = stripMap u.map w := rfl

include hρ hRecover in
/-- The same recovery sends the actual ordinary centre to zero. This is
derived from the original-radius injectivity, not added to a weak Q. -/
theorem ordinaryRecovery_zero_of_canonical_certificate (w : Point) :
    Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame w, 0) = 0 := by
  let q : Square := (stripParameter w.1, chordParameter w.2)
  have h := hRecover q ((core u).map q) (by
    simpa only [sub_self, norm_zero] using hρ)
  simp only [sub_self] at h
  change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0
  apply C.tube.tube_injective w h.1 (mem_ball_self C.tube.radius_pos)
  calc
    C.tube.tube (w,
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0)) =
        mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
          (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0)) := by
      rw [← C.tube.compactTube_pullback, C.compactTube_eq]
    _ = (core u).map q := h.2
    _ = C.tube.tube (w, 0) := (phaseReadout_ordinaryTube_zero G φ axes u C w).symm

variable {K : Floer.ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- The nonlinear transition is constructed from the original Q and the
literal preglue readout. This definition does not choose a recovery. -/
def ordinaryPhaseFibreRecovery
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (z : Point) (v : Fibre) : Fibre :=
  Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame (z + (shift, 0)),
    A.readout (stripMap W.features z, v) - ι (stripMap u.map (z + (shift, 0))))

include hρ hU hKU hQ hRecover in
/-- At an actual ordinary collar point, the original nonlinear Q
transition has the actual reverse readout as its fibre derivative, and
recovers the physical map on a neighborhood of the original zero. -/
theorem ordinaryPhaseFibreRecovery_firstDerivative
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap centre z = stripMap u.map (z + (shift, 0))) :
    let f := ordinaryPhaseFibreRecovery G φ axes u C Q A W shift z
    let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift
      (fun _ : Point ↦ (0 : Fibre)) z
    ContDiffAt ℝ ∞ f 0 ∧ f 0 = 0 ∧ HasFDerivAt f N 0 ∧
      ∀ᶠ v in 𝓝 (0 : Fibre), f v ∈ ball (0 : Fibre) C.tube.radius ∧
        C.tube.tube (z + (shift, 0), f v) = W.tube.tube (z, v) := by
  let q : Square :=
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  let a := mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q
  let b := stripMap W.features z
  let J : Fibre → Ambient := fun v ↦ A.readout (b, v)
  let H : Fibre → Ambient := fun v ↦
    mixedStageCompatibleCoreSpatialAmbient G φ axes (core u) (a, v)
  let f := ordinaryPhaseFibreRecovery G φ axes u C Q A W shift z
  let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift
    (fun _ : Point ↦ (0 : Fibre)) z
  have hBase : (core u).map q = stripMap u.map (z + (shift, 0)) := rfl
  have hJ (v : Fibre) (hv : v ∈ ball (0 : Fibre) A.radius) :
      J v = ι (W.tube.tube (z, v)) := by
    simpa only [J, b, cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using W.readout_tube z hz v hv
  have hWZero : W.tube.tube (z, 0) = stripMap centre z := by
    have h := W.tube.stripMap_eq_tube_fullBoundedValue W.tube.zero_mem_region hz
    rw [_root_.map_zero] at h
    change stripMap (W.tube.map 0) z = W.tube.tube (z, 0) at h
    rw [W.centre_map] at h
    exact h.symm
  have hJZero : J 0 = ι ((core u).map q) := by
    rw [hJ 0 (mem_ball_self A.radius_pos), hWZero, hPoint, hBase]
  have hfZero : f 0 = 0 := by
    change Q (a, J 0 - ι ((core u).map q)) = 0
    rw [hJZero, sub_self]
    exact ordinaryRecovery_zero_of_canonical_certificate
      G φ axes u C ρ Q hρ hRecover (z + (shift, 0))
  have hJsmooth : ContDiff ℝ ∞ J :=
    A.readout_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hPair : (a, J 0 - ι ((core u).map q)) ∈ U ×ˢ ball (0 : Ambient) ρ := by
    rw [hJZero, sub_self]
    exact ⟨hKU (mem_range_self q), mem_ball_self hρ⟩
  have hf : ContDiffAt ℝ ∞ f 0 :=
    (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hPair)).comp 0
      (contDiffAt_const.prodMk (hJsmooth.contDiffAt.sub contDiffAt_const))
  have hNear : ∀ᶠ v in 𝓝 (0 : Fibre), ‖J v - ι ((core u).map q)‖ < ρ :=
    ((hJsmooth.continuous.sub continuous_const).norm.continuousAt).eventually
      (isOpen_Iio.mem_nhds (by simpa only [hJZero, sub_self, norm_zero] using hρ))
  have hRead : ∀ᶠ v in 𝓝 (0 : Fibre), f v ∈ ball (0 : Fibre) C.tube.radius ∧
      C.tube.tube (z + (shift, 0), f v) = W.tube.tube (z, v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self A.radius_pos), hNear] with v hv hsmall
    have hsmall' : ‖ι (W.tube.tube (z, v)) - ι ((core u).map q)‖ < ρ := by
      rwa [← hJ v hv]
    have h := hRecover q (W.tube.tube (z, v)) hsmall'
    have hfv : f v = Q (a, ι (W.tube.tube (z, v)) - ι ((core u).map q)) := by
      change Q (a, J v - ι ((core u).map q)) = _
      rw [hJ v hv]
    refine ⟨hfv.symm ▸ h.1, ?_⟩
    rw [← C.tube.compactTube_pullback, C.compactTube_eq]
    exact (congrArg (fun x : Fibre ↦ mixedStageCompatibleCoreSpatialCompactTube
      G φ axes (core u) C.frame (q, x)) hfv).trans h.2
  have hEq : (fun v ↦ H (f v)) =ᶠ[𝓝 (0 : Fibre)] J := by
    filter_upwards [hRead, isOpen_ball.mem_nhds (mem_ball_self A.radius_pos)] with v hr hv
    calc
      H (f v) = ι (C.tube.tube (z + (shift, 0), f v)) :=
        mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes (core u) C.frame
          C.tube C.compactTube_eq (z + (shift, 0)) (f v)
      _ = ι (W.tube.tube (z, v)) := congrArg ι hr.2
      _ = J v := (hJ v hv).symm
  let Vord := fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) (a, f 0)
  let Vpre := fiberDerivative A.readout (b, (0 : Fibre))
  have hHD : HasFDerivAt H Vord (f 0) := hasFDerivAt_fiberDerivative _
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)).differentiable (by simp) _)
  have hJD : HasFDerivAt J Vpre 0 := hasFDerivAt_fiberDerivative _
    (A.readout_smooth.differentiable (by simp) _)
  have hComp : HasFDerivAt (fun v ↦ H (f v)) (Vord.comp (fderiv ℝ f 0)) 0 :=
    hHD.comp 0 (hf.differentiableAt (by simp)).hasFDerivAt
  have hDerivative : Vord.comp (fderiv ℝ f 0) = Vpre := by
    rw [← hComp.fderiv, ← hJD.fderiv]
    exact hEq.fderiv_eq
  have hDomain : (a, f 0) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) := by
    rw [hfZero]
    exact mem_coefficientDomain_of_tube G φ axes (core u) C.frame
      C.tube C.compactTube_eq (z + (shift, 0)) 0 (mem_ball_self C.tube.radius_pos)
  have hDN : fderiv ℝ f 0 = N := by
    apply ContinuousLinearMap.ext
    intro v
    calc
      fderiv ℝ f 0 v = mixedStageCompatibleCoreSpatialRead G φ axes (core u) (a, f 0)
          (Vord (fderiv ℝ f 0 v)) :=
        (mixedStageCompatibleCoreSpatialRead_apply G φ axes (core u) (a, f 0) hDomain _).symm
      _ = mixedStageCompatibleCoreSpatialRead G φ axes (core u) (a, f 0) (Vpre v) :=
        congrArg (mixedStageCompatibleCoreSpatialRead G φ axes (core u) (a, f 0))
          (DFunLike.congr_fun hDerivative v)
      _ = N v := by
        change mixedStageCompatibleCoreSpatialRead G φ axes (core u) (a, f 0) (Vpre v) =
          mixedStageCompatibleCoreSpatialRead G φ axes (core u) (a, 0) (Vpre v)
        rw [hfZero]
  refine ⟨hf, hfZero, ?_, hRead⟩
  rw [← hDN]
  exact (hf.differentiableAt (by simp)).hasFDerivAt

include hρ hU hKU hQ hRecover in
/-- The original reference chart reads the same nonlinear Q transition
on a neighbourhood of zero. Only its calibration on the original
component tube is used; no preglue full-ball comparison is assumed. -/
theorem ordinaryPhysicalPhase_reference_fibre_germ
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap centre z = stripMap u.map (z + (shift, 0)))
    (Π : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
      (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞)
    (a₀ : ℝ) (e : Fibre ≃L[ℝ] Fibre) (r : ℝ) (hr : 0 < r)
    (hReference : ∀ v ∈ ball (0 : Fibre) r,
      (z + (shift, 0) - (a₀, 0), v) ∈ Π.source ∧
      Π (z + (shift, 0) - (a₀, 0), v) =
        (z + (shift, 0) - (a₀, 0), C.tube.tube (z + (shift, 0), e v))) :
    let f := ordinaryPhaseFibreRecovery G φ axes u C Q A W shift z
    let read := fun v : Fibre ↦
      e (Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v))).2
    read =ᶠ[𝓝 (0 : Fibre)] f ∧
      HasFDerivAt read
        (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift
          (fun _ : Point ↦ (0 : Fibre)) z) 0 ∧
      ∀ᶠ v in 𝓝 (0 : Fibre),
        (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v)) ∈ Π.target := by
  let f := ordinaryPhaseFibreRecovery G φ axes u C Q A W shift z
  let read := fun v : Fibre ↦
    e (Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v))).2
  obtain ⟨hf, hfZero, hDf, hRecoverNear⟩ :=
    ordinaryPhaseFibreRecovery_firstDerivative G φ axes u C ρ U Q
      hρ hU hKU hQ hRecover A W shift hz hPoint
  have hContinuous : ContinuousAt (fun v : Fibre ↦ e.symm (f v)) 0 :=
    e.symm.continuous.continuousAt.comp hf.continuousAt
  have hSmall : ∀ᶠ v in 𝓝 (0 : Fibre), e.symm (f v) ∈ ball (0 : Fibre) r :=
    hContinuous.eventually (isOpen_ball.mem_nhds (by
      simpa only [hfZero, map_zero] using (mem_ball_self hr : (0 : Fibre) ∈ ball 0 r)))
  have hRead : ∀ᶠ v in 𝓝 (0 : Fibre), read v = f v ∧
      (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v)) ∈ Π.target := by
    filter_upwards [hSmall, hRecoverNear] with v hv hphysical
    obtain ⟨hsource, hforward⟩ := hReference (e.symm (f v)) hv
    have hpoint : Π (z + (shift, 0) - (a₀, 0), e.symm (f v)) =
        (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v)) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply, hphysical.2] using hforward
    have hinverse :
        Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v)) =
          (z + (shift, 0) - (a₀, 0), e.symm (f v)) :=
      (congrArg (fun y : Point × Pt ↦ Π.symm y) hpoint).symm.trans (Π.left_inv hsource)
    refine ⟨?_, hpoint ▸ Π.map_source hsource⟩
    change e (Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v))).2 = f v
    rw [hinverse]
    exact e.apply_symm_apply (f v)
  have hGerm : read =ᶠ[𝓝 (0 : Fibre)] f := hRead.mono (fun _ h ↦ h.1)
  exact ⟨hGerm, hDf.congr_of_eventuallyEq hGerm, hRead.mono (fun _ h ↦ h.2)⟩

include hρ hU hKU hQ hRecover in
/-- The differential of the actual retained reference inverse cancels
the actual variable forward readout at the same ordinary collar point.
This is an equality of continuous linear maps, not a constant-frame
assumption on a neighbourhood. -/
theorem ordinaryPhysicalPhase_reference_forward_derivative
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap centre z = stripMap u.map (z + (shift, 0)))
    (Π : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
      (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞)
    (a₀ : ℝ) (e : Fibre ≃L[ℝ] Fibre) (r : ℝ) (hr : 0 < r)
    (hReference : ∀ v ∈ ball (0 : Fibre) r,
      (z + (shift, 0) - (a₀, 0), v) ∈ Π.source ∧
      Π (z + (shift, 0) - (a₀, 0), v) =
        (z + (shift, 0) - (a₀, 0), C.tube.tube (z + (shift, 0), e v))) :
    (fderiv ℝ (fun v : Fibre ↦
        e (Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v))).2) 0).comp
      (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift
        (fun _ : Point ↦ (0 : Fibre)) z) =
      ContinuousLinearMap.id ℝ Fibre := by
  obtain ⟨_, hD, _⟩ := ordinaryPhysicalPhase_reference_fibre_germ
    G φ axes u C ρ U Q hρ hU hKU hQ hRecover A W shift hz hPoint Π a₀ e r hr hReference
  rw [hD.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact (ordinaryOffCentreReadout_inverse G φ axes u A C W shift
    (fun _ : Point ↦ (0 : Fibre)) hz (mem_ball_self C.tube.radius_pos)
    ((phaseReadout_ordinaryTube_zero G φ axes u C (z + (shift, 0))).trans hPoint.symm) v).1


include hρ hU hKU hQ hRecover in
/-- The same cancellation holds for the literal already supplied Q
coordinate of the physical centre. At this actual ordinary point its
coordinate is proved to be zero, without replacing the global field. -/
theorem ordinaryPhysicalPhase_reference_recovered_forward_derivative
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap centre z = stripMap u.map (z + (shift, 0)))
    (Π : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
      (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞)
    (a₀ : ℝ) (e : Fibre ≃L[ℝ] Fibre) (r : ℝ) (hr : 0 < r)
    (hReference : ∀ v ∈ ball (0 : Fibre) r,
      (z + (shift, 0) - (a₀, 0), v) ∈ Π.source ∧
      Π (z + (shift, 0) - (a₀, 0), v) =
        (z + (shift, 0) - (a₀, 0), C.tube.tube (z + (shift, 0), e v))) :
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift
      (fun q ↦ ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0))))
    (fderiv ℝ (fun v : Fibre ↦
        e (Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v))).2) 0).comp
      (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z) =
      ContinuousLinearMap.id ℝ Fibre := by
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift
    (fun q ↦ ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0))))
  have hξzero : ξ z = 0 := by
    change Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
      (z + (shift, 0)), ι (stripMap centre z) - ι (stripMap u.map (z + (shift, 0)))) = 0
    rw [hPoint, sub_self]
    exact ordinaryRecovery_zero_of_canonical_certificate
      G φ axes u C ρ Q hρ hRecover (z + (shift, 0))
  have hM : ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z =
      ordinaryOffCentreToPreglueReadout G φ axes u A C W shift
        (fun _ : Point ↦ (0 : Fibre)) z := by
    simp only [ordinaryOffCentreToPreglueReadout, hξzero]
  change (fderiv ℝ (fun v : Fibre ↦
      e (Π.symm (z + (shift, 0) - (a₀, 0), W.tube.tube (z, v))).2) 0).comp
    (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z) = _
  rw [hM]
  exact ordinaryPhysicalPhase_reference_forward_derivative G φ axes u C ρ U Q
    hρ hU hKU hQ hRecover A W shift hz hPoint Π a₀ e r hr hReference

include hρ hU hKU hQ hRecover in
/-- On the literal negative far collar, the production beyond field
supplies the physical point equality. The phase differential therefore
cancels the actual forward frame formed with the SAME original Q. -/
theorem negative_beyond_originalPhase_recovered_forward_derivative
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {coordinates : ChordFlowCoordinates
      (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
      (form := sphereProductForm (Dart E))
      P G.vertexConstraint (edgeStage stage) i.val X}
    {w : ContinuationStrip K lower upper input i.val}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hBeyond : z.1 ≤ -(R / 2) - 1)
    (Π : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
      (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞)
    (a₀ : ℝ) (e : Fibre ≃L[ℝ] Fibre) (r : ℝ) (hr : 0 < r)
    (hReference : ∀ v ∈ ball (0 : Fibre) r,
      (z + (R, 0) - (a₀, 0), v) ∈ Π.source ∧
      Π (z + (R, 0) - (a₀, 0), v) =
        (z + (R, 0) - (a₀, 0), C.tube.tube (z + (R, 0), e v))) :
    let W := T.frames R hR
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
      (negativeOrdinaryAmbientDifference coordinates w u ι R)
    (fderiv ℝ (fun v : Fibre ↦
        e (Π.symm (z + (R, 0) - (a₀, 0), W.tube.tube (z, v))).2) 0).comp
      (ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W R ξ z) =
      ContinuousLinearMap.id ℝ Fibre := by
  have hPoint := (T.preglue_at.at_length R hR).beyond z hz hBeyond
  simpa only [negativeOrdinaryAmbientDifference] using
    ordinaryPhysicalPhase_reference_recovered_forward_derivative
      G φ axes u C ρ U Q hρ hU hKU hQ hRecover T.coefficients (T.frames R hR)
      R hz hPoint Π a₀ e r hr hReference

include hρ hU hKU hQ hRecover in
/-- The reflected production collar gives the corresponding cancellation
at the original source z−(R,0). The positive Q field is retained literally,
including its original subtraction spelling. -/
theorem positive_beyond_originalPhase_recovered_forward_derivative
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {coordinates : ChordFlowCoordinates
      (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
      (form := sphereProductForm (Dart E))
      P G.vertexConstraint (edgeStage stage) o.val X}
    {w : ContinuationStrip K lower upper o.val output}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hBeyond : R / 2 + 1 ≤ z.1)
    (Π : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
      (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞)
    (a₀ : ℝ) (e : Fibre ≃L[ℝ] Fibre) (r : ℝ) (hr : 0 < r)
    (hReference : ∀ v ∈ ball (0 : Fibre) r,
      (z - (R, 0) - (a₀, 0), v) ∈ Π.source ∧
      Π (z - (R, 0) - (a₀, 0), v) =
        (z - (R, 0) - (a₀, 0), C.tube.tube (z - (R, 0), e v))) :
    let W := T.frames R hR
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
      (positiveOrdinaryAmbientDifference coordinates w u ι R)
    (fderiv ℝ (fun v : Fibre ↦
        e (Π.symm (z - (R, 0) - (a₀, 0), W.tube.tube (z, v))).2) 0).comp
      (ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (-R) ξ z) =
      ContinuousLinearMap.id ℝ Fibre := by
  have hPoint : stripMap (positiveBreakingPreglue coordinates w u R) z =
      stripMap u.map (z + (-R, 0)) := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      (T.preglue_at.at_length R hR).beyond z hz hBeyond
  have hReference' : ∀ v ∈ ball (0 : Fibre) r,
      (z + (-R, 0) - (a₀, 0), v) ∈ Π.source ∧
      Π (z + (-R, 0) - (a₀, 0), v) =
        (z + (-R, 0) - (a₀, 0), C.tube.tube (z + (-R, 0), e v)) := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hReference
  simpa only [positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero] using
    ordinaryPhysicalPhase_reference_recovered_forward_derivative
      G φ axes u C ρ U Q hρ hU hKU hQ hRecover T.coefficients (T.frames R hR)
      (-R) hz hPoint Π a₀ e r hr hReference'

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
