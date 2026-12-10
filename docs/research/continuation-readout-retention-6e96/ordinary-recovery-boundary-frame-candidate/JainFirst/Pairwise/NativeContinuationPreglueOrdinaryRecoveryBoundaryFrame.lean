module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal
public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed
public import JainFirst.Unconditional.ContinuationBreakingTraces.Paper
public import JainFirst.Pairwise.TrineSpatialGluingTrace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Actual boundary frame maps for the same initial ordinary recovery

UNCOMPILED RESEARCH CANDIDATE. The recovery Q, ordinary tube C and
preglue frame family T are fixed throughout. The existing certificate
BreakingBoundaryTraces T supplies its original two-sided small-fibre
boundary test. A genuine local inverse of the finite Q transition gives
both derivative plane maps. No equality of arbitrary brane tangent
presentations is inferred from equality of their physical supports.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
  (mem_coefficientDomain_of_tube)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

/-- A genuine local fibre equivalence identifies both linear planes.
The inverse map used in the proof comes from the inverse function theorem;
its derivative is not an additional premise. -/
private theorem recoveryBoundary_linearEquiv_planes
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : X → X) (L : X ≃L[ℝ] X)
    (hf : ContDiffAt ℝ ∞ f 0) (hD : HasFDerivAt f L.toContinuousLinearMap 0)
    (P Q : Submodule ℝ X)
    (hTrace : ∀ᶠ x in 𝓝 (0 : X), f x ∈ Q ↔ x ∈ P) :
    MapsTo L P Q ∧ MapsTo L.symm Q P := by
  have hf0 : f 0 ∈ Q := hTrace.self_of_nhds.mpr P.zero_mem
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hTrace
  have hForward : MapsTo L P Q :=
    TrineGluing.mapsTo_derivative_plane_of_fibre f L.toContinuousLinearMap hD P Q hr
      (fun x hx hxr ↦ (hBall hxr).mpr hx)
  have hInfinity : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hD hInfinity
  have he0 : (0 : X) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hD hInfinity
  have hef0 : f 0 ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hD hInfinity
  have hi0 : e.symm (f 0) = 0 := e.left_inv he0
  have hiD : HasFDerivAt e.symm L.symm.toContinuousLinearMap (f 0) := by
    simpa only [e, ContDiffAt.toOpenPartialHomeomorph, HasStrictFDerivAt.localInverse]
      using (hf.hasStrictFDerivAt hD hInfinity).to_localInverse.hasFDerivAt
  let g : X → X := fun y ↦ e.symm (f 0 + y)
  have hiD0 : HasFDerivAt e.symm L.symm.toContinuousLinearMap (f 0 + 0) := by
    simpa only [add_zero] using hiD
  have hgD : HasFDerivAt g L.symm.toContinuousLinearMap 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      hiD0.comp 0 ((hasFDerivAt_id (0 : X)).const_add (f 0))
  have hg0 : g 0 = 0 := by simp only [g, add_zero, hi0]
  have hgT : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg0] using hgD.continuousAt.tendsto
  have hTarget : ∀ᶠ y in 𝓝 (0 : X), f 0 + y ∈ e.target := by
    have ht : Tendsto (fun y : X ↦ f 0 + y) (𝓝 0) (𝓝 (f 0)) := by
      simpa only [add_zero] using (continuous_const.add continuous_id).tendsto (0 : X)
    exact ht.eventually (e.open_target.mem_nhds hef0)
  have hReverse : ∀ᶠ y in 𝓝 (0 : X), y ∈ Q → g y ∈ P := by
    filter_upwards [hTarget, hgT.eventually hTrace] with y hy hty hyQ
    apply hty.mp
    have heq : f (g y) = f 0 + y := e.right_inv hy
    rw [heq]
    exact Q.add_mem hf0 hyQ
  obtain ⟨r', hr', hBall'⟩ := Metric.mem_nhds_iff.mp hReverse
  exact ⟨hForward,
    TrineGluing.mapsTo_derivative_plane_of_fibre g L.symm.toContinuousLinearMap hgD Q P hr'
      (fun y hy hyr ↦ hBall' hyr hy)⟩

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
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance recoveryBoundaryJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {K : ContinuationData (I := Iₛ) (M := Pt) σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}
  {input output : C(ChordInterval, Pt)} {preglue : ℝ → C(Square, Pt)}
  (C : CompletedPhysicalSection G φ axes u δ)
  (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
  (B : BreakingBoundaryTraces T)
  (ρ : ℝ) (U : Set Features) (Q : Features × Ambient → Fibre)
  (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
  (hRecover : ∀ (q : Square) (y : Pt),
    ‖ι y - ι ((core u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
      ι y - ι ((core u).map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
        ι y - ι ((core u).map q))) = y)
  (ε : ℝ) (hερ : ε ≤ ρ)
  (hTrace : ∀ (side : Bool) (s : ℝ) (y : Pt),
    y ∈ (mixedStageBoundaryBrane G φ stage side).support →
    let q : Square := (stripParameter s, if side then chordFinish else chordStart)
    ‖ι y - ι ((core u).map q)‖ < ε →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
      ι y - ι ((core u).map q)) ∈ C.planes side s)

include hU hKU hQ hRecover hερ hTrace in
/-- Both literal off-centre readouts preserve the original boundary planes.
The boundary support identity is the actual endpoint collar identity.
The two-sided small-fibre premise is the already proved certificate of
the same T. No plane map, tangent equality, local inverse, or replacement
Q is postulated. -/
theorem originalOrdinary_recovery_boundary_readout_maps
    (R : ℝ) (hR : B.start ≤ R) (side : Bool) (s shift : ℝ)
    (hTrack : (if side then upper else lower) (stripParameter s) =
      (mixedStageBoundaryBrane G φ stage side).support)
    (hNear : ‖ι (stripMap (preglue R) (s, if side then 1 else 0)) -
      ι (stripMap u.map ((s, if side then 1 else 0) + (shift, 0)))‖ < ε) :
    let W := T.frames R (B.start_le.trans hR)
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift (fun z : Point ↦
      ι (stripMap (preglue R) z) - ι (stripMap u.map (z + (shift, 0))))
    let z : Point := (s, if side then 1 else 0)
    MapsTo (ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W shift ξ z)
        (C.planes side (s + shift)) (W.planes side s) ∧
      MapsTo (preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W shift ξ z)
        (W.planes side s) (C.planes side (s + shift)) := by
  let W := T.frames R (B.start_le.trans hR)
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift (fun z : Point ↦
    ι (stripMap (preglue R) z) - ι (stripMap u.map (z + (shift, 0))))
  let z : Point := (s, if side then 1 else 0)
  let q : Square := (stripParameter (s + shift), if side then chordFinish else chordStart)
  let a := mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q
  let b := stripMap W.features z
  let J : Fibre → Ambient := fun v ↦ T.coefficients.readout (b, v)
  let H : Fibre → Ambient := fun v ↦ mixedStageCompatibleCoreSpatialAmbient G φ axes (core u) (a, v)
  let f : Fibre → Fibre := fun v ↦ Q (a, J v - ι ((core u).map q))
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W shift ξ z
  let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W shift ξ z
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hq : (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2) = q := by
    refine Prod.ext (by simp only [z, q, Prod.fst_add]) ?_
    cases side
    · simpa only [z, q, Prod.snd_add, add_zero] using chordParameter_zero_eq
    · simpa only [z, q, Prod.snd_add, add_zero] using chordParameter_one_eq
  have ha : mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
      (z + (shift, 0)) = a := by
    change mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
      (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2) = a
    rw [hq]
  have hBase : (core u).map q = stripMap u.map (z + (shift, 0)) := by
    change u.map q = u.map (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
    rw [hq]
  have hJ (v : Fibre) (hv : v ∈ ball (0 : Fibre) T.coefficients.radius) :
      J v = ι (W.tube.tube (z, v)) := by
    simpa only [J, b, cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using W.readout_tube z hz v hv
  have hJ0 : J 0 = ι (stripMap (preglue R) z) :=
    (hJ 0 (mem_ball_self T.coefficients.radius_pos)).trans
      (congrArg ι (tube_zero W z))
  have hf0 : f 0 = ξ z := by
    change Q (a, J 0 - ι ((core u).map q)) =
      Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
        (z + (shift, 0)), ι (stripMap (preglue R) z) - ι (stripMap u.map (z + (shift, 0))))
    rw [ha, hJ0, hBase]
  have hNear0 : ‖J 0 - ι ((core u).map q)‖ < ε := by
    rw [hJ0, hBase]
    exact hNear
  have hJsmooth : ContDiff ℝ ∞ J :=
    T.coefficients.readout_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hPair : (a, J 0 - ι ((core u).map q)) ∈ U ×ˢ ball (0 : Ambient) ρ :=
    ⟨hKU (mem_range_self q), mem_ball_zero_iff.mpr (hNear0.trans_le hερ)⟩
  have hf : ContDiffAt ℝ ∞ f 0 :=
    (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hPair)).comp 0
      (contDiffAt_const.prodMk (hJsmooth.contDiffAt.sub contDiffAt_const))
  have hNearGerm : ∀ᶠ v in 𝓝 (0 : Fibre), ‖J v - ι ((core u).map q)‖ < ε :=
    ((hJsmooth.continuous.sub continuous_const).norm.continuousAt).eventually
      (isOpen_Iio.mem_nhds hNear0)
  have hRead (v : Fibre) (hv : v ∈ ball (0 : Fibre) T.coefficients.radius)
      (hSmall : ‖J v - ι ((core u).map q)‖ < ρ) :
      f v ∈ ball (0 : Fibre) C.tube.radius ∧
        C.tube.tube (z + (shift, 0), f v) = W.tube.tube (z, v) := by
    have hSmall' : ‖ι (W.tube.tube (z, v)) - ι ((core u).map q)‖ < ρ := by
      rw [← hJ v hv]
      exact hSmall
    have hr := hRecover q (W.tube.tube (z, v)) hSmall'
    have hfv : f v = Q (a, ι (W.tube.tube (z, v)) - ι ((core u).map q)) := by
      change Q (a, J v - ι ((core u).map q)) = _
      rw [hJ v hv]
    refine ⟨hfv.symm ▸ hr.1, ?_⟩
    calc
      C.tube.tube (z + (shift, 0), f v)
          = C.tube.compactTube
              ((stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2), f v) :=
            (C.tube.compactTube_pullback (z + (shift, 0)) (f v)).symm
      _ = mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame (q, f v) := by
        rw [C.compactTube_eq, hq]
      _ = W.tube.tube (z, v) := by simpa only [hfv] using hr.2
  have hRead0 := hRead 0 (mem_ball_self T.coefficients.radius_pos) (hNear0.trans_le hερ)
  have hx : ξ z ∈ ball (0 : Fibre) C.tube.radius := hf0 ▸ hRead0.1
  have hPoint : C.tube.tube (z + (shift, 0), ξ z) = stripMap (preglue R) z := by
    rw [← hf0]
    exact hRead0.2.trans (tube_zero W z)
  have hEq : (fun v ↦ H (f v)) =ᶠ[𝓝 (0 : Fibre)] J := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self T.coefficients.radius_pos), hNearGerm]
      with v hv hsmall
    calc
      H (f v) = ι (C.tube.tube (z + (shift, 0), f v)) := by
        simpa only [H, ha] using mixedStageCompatibleCoreSpatialAmbient_eq_tube
          G φ axes (core u) C.frame C.tube C.compactTube_eq (z + (shift, 0)) (f v)
      _ = ι (W.tube.tube (z, v)) := congrArg ι (hRead v hv (hsmall.trans_le hερ)).2
      _ = J v := (hJ v hv).symm
  let Vord := fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) (a, f 0)
  let Vpre := fiberDerivative T.coefficients.readout (b, (0 : Fibre))
  have hHD : HasFDerivAt H Vord (f 0) := hasFDerivAt_fiberDerivative _
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)).differentiable (by simp) _)
  have hJD : HasFDerivAt J Vpre 0 := hasFDerivAt_fiberDerivative _
    (T.coefficients.readout_smooth.differentiable (by simp) _)
  have hComp : HasFDerivAt (fun v ↦ H (f v)) (Vord.comp (fderiv ℝ f 0)) 0 :=
    hHD.comp 0 (hf.differentiableAt (by simp)).hasFDerivAt
  have hDerivative : Vord.comp (fderiv ℝ f 0) = Vpre := by
    rw [← hComp.fderiv, ← hJD.fderiv]
    exact hEq.fderiv_eq
  have hDomain : (a, f 0) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) := by
    simpa only [ha, hf0] using mem_coefficientDomain_of_tube G φ axes (core u) C.frame
      C.tube C.compactTube_eq (z + (shift, 0)) (ξ z) hx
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
          mixedStageCompatibleCoreSpatialRead G φ axes (core u)
            (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
              (z + (shift, 0)), ξ z) (Vpre v)
        rw [ha, hf0]
  obtain ⟨hMFrame, hNFrame⟩ := ordinaryOffCentreReadout_eq_frames
    G φ axes u T.coefficients C W shift ξ hz hx hPoint
  let L : Fibre ≃L[ℝ] Fibre :=
    (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.trans
      (C.tube.tube_frame (z + (shift, 0)) (ξ z) hx : Fibre ≃L[ℝ] Fibre)
  have hL : L.toContinuousLinearMap = N := by
    apply ContinuousLinearMap.ext
    intro v
    exact (DFunLike.congr_fun hNFrame v).symm
  have hLs : L.symm.toContinuousLinearMap = M := by
    apply ContinuousLinearMap.ext
    intro v
    exact (DFunLike.congr_fun hMFrame v).symm
  have hDF : HasFDerivAt f L.toContinuousLinearMap 0 := by
    rw [hL, ← hDN]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hWTrace (v : Fibre) (hv : v ∈ ball (0 : Fibre) B.radius) :
      W.tube.tube (z, v) ∈ (mixedStageBoundaryBrane G φ stage side).support ↔
        v ∈ W.planes side s := by
    cases side
    · change W.tube.tube ((s, 0), v) ∈ (mixedStageBoundaryBrane G φ stage false).support ↔ _
      rw [← hTrack]
      exact B.lower_iff R hR s v hv
    · change W.tube.tube ((s, 1), v) ∈ (mixedStageBoundaryBrane G φ stage true).support ↔ _
      rw [← hTrack]
      exact B.upper_iff R hR s v hv
  have hFTrace : ∀ᶠ v in 𝓝 (0 : Fibre), f v ∈ C.planes side (s + shift) ↔
      v ∈ W.planes side s := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self B.radius_pos), hNearGerm]
      with v hv hsmall
    have hvA : v ∈ ball (0 : Fibre) T.coefficients.radius := (ball_subset_ball B.radius_le) hv
    have hReadv := hRead v hvA (hsmall.trans_le hερ)
    constructor
    · intro hfv
      apply (hWTrace v hv).mp
      rw [← hReadv.2]
      have hPull : C.tube.tube (z + (shift, 0), f v) =
          mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame (q, f v) := by
        calc
          _ = C.tube.compactTube
              ((stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2), f v) :=
            (C.tube.compactTube_pullback (z + (shift, 0)) (f v)).symm
          _ = _ := by rw [C.compactTube_eq, hq]
      rw [hPull]
      exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes (core u) C.frame
        side (s + shift) (f v) hfv
    · intro hvP
      have hbr := (hWTrace v hv).mpr hvP
      have hsmall' : ‖ι (W.tube.tube (z, v)) - ι ((core u).map q)‖ < ε := by
        rw [← hJ v hvA]
        exact hsmall
      have ht := hTrace side (s + shift) (W.tube.tube (z, v)) hbr hsmall'
      change Q (a, J v - ι ((core u).map q)) ∈ C.planes side (s + shift)
      rw [hJ v hvA]
      exact ht
  obtain ⟨hForward, hReverse⟩ := recoveryBoundary_linearEquiv_planes f L hf hDF
    (W.planes side s) (C.planes side (s + shift)) hFTrace
  change MapsTo M (C.planes side (s + shift)) (W.planes side s) ∧
    MapsTo N (W.planes side s) (C.planes side (s + shift))
  change MapsTo L.toContinuousLinearMap _ _ at hForward
  change MapsTo L.symm.toContinuousLinearMap _ _ at hReverse
  rw [hL] at hForward
  rw [hLs] at hReverse
  exact ⟨hReverse, hForward⟩

include hU hKU hQ hRecover hερ hTrace in
/-- For the same initial Q and the same negative frame family, both plane
maps hold on the entire ordinary half-strip. The needed closed-strip
ambient smallness is derived from the original matched end jets and
endpoint rate. Only the eventual neck threshold is increased. -/
theorem eventually_negative_originalOrdinary_boundary_readout_maps
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper input i.val}
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BN : BreakingBoundaryTraces TN.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage))
    (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ hR : BN.start ≤ R, ∀ (side : Bool) (s : ℝ), s ≤ -(R / 4) →
      let W := TN.frames R (BN.start_le.trans hR)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let z : Point := (s, if side then 1 else 0)
      MapsTo (ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ z)
          (C.planes side (s + R)) (W.planes side s) ∧
        MapsTo (preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ z)
          (W.planes side s) (C.planes side (s + R)) := by
  obtain ⟨rate, hrate, _hgap, Bambient, _hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl TN.preglue_at hRate hcol
  have hValue : ∀ᶠ R in atTop, ∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
      ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
        Bambient * Real.exp (-(rate * (R / 4))) := by
    filter_upwards [hAmbient] with R hR
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hR.1
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  filter_upwards [hValue, hexp.eventually (Iio_mem_nhds hε)] with R hValueR hsmall
  intro hR side s hs
  have hFour : (4 : ℝ) ≤ R := TN.preglue_at.four_le.trans (BN.start_le.trans hR)
  have hsCollar : s ≤ 0 := by linarith
  have hc : NegativeCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  have hTrack : (if side then upper else lower) (stripParameter s) =
      (mixedStageBoundaryBrane G φ stage side).support := by
    cases side
    · change lower (stripParameter s) = (graphBranes G φ Floer.V2.Label.vertex).support
      rw [graphBranes_support]
      exact hcol.lower_eq _ hc
    · change upper (stripParameter s) = (nativeStageBrane stage).support
      rw [nativeStageBrane_support]
      exact hcol.upper_eq _ hc
  let z : Point := (s, if side then 1 else 0)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hNear : ‖ι (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z + (R, 0)))‖ < ε :=
    (hValueR z hz hs).trans_lt hsmall
  simpa only [negativeOrdinaryAmbientDifference] using
    originalOrdinary_recovery_boundary_readout_maps G φ axes u C TN.toBreakingFrameFamily BN
      ρ U Q hU hKU hQ hRecover ε hερ hTrace R hR side s R hTrack hNear

include hU hKU hQ hRecover hερ hTrace in
/-- The positive ordinary half-strip has the same two plane maps for the
same Q and actual positive frame family. The ordinary source is exactly
s − R; the tuple subtraction is normalized explicitly. -/
theorem eventually_positive_originalOrdinary_boundary_readout_maps
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper o.val output}
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BP : BreakingBoundaryTraces TP.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage))
    (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ hR : BP.start ≤ R, ∀ (side : Bool) (s : ℝ), R / 4 ≤ s →
      let W := TP.frames R (BP.start_le.trans hR)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let z : Point := (s, if side then 1 else 0)
      MapsTo (ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ z)
          (C.planes side (s - R)) (W.planes side s) ∧
        MapsTo (preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ z)
          (W.planes side s) (C.planes side (s - R)) := by
  obtain ⟨rate, hrate, _hgap, Bambient, _hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl TP.preglue_at hRate hcol
  have hValue : ∀ᶠ R in atTop, ∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
      ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
        Bambient * Real.exp (-(rate * (R / 4))) := by
    filter_upwards [hAmbient] with R hR
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hR.1
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  filter_upwards [hValue, hexp.eventually (Iio_mem_nhds hε)] with R hValueR hsmall
  intro hR side s hs
  have hFour : (4 : ℝ) ≤ R := TP.preglue_at.four_le.trans (BP.start_le.trans hR)
  have hsCollar : (1 : ℝ) ≤ s := by linarith
  have hc : PositiveCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  have hTrack : (if side then upper else lower) (stripParameter s) =
      (mixedStageBoundaryBrane G φ stage side).support := by
    cases side
    · change lower (stripParameter s) = (graphBranes G φ Floer.V2.Label.vertex).support
      rw [graphBranes_support]
      exact hcol.lower_eq _ hc
    · change upper (stripParameter s) = (nativeStageBrane stage).support
      rw [nativeStageBrane_support]
      exact hcol.upper_eq _ hc
  let z : Point := (s, if side then 1 else 0)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hNearSub : ‖ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z - (R, 0)))‖ < ε :=
    (hValueR z hz hs).trans_lt hsmall
  have hNear : ‖ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z + (-R, 0)))‖ < ε := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hNearSub
  simpa only [positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero] using
    originalOrdinary_recovery_boundary_readout_maps G φ axes u C TP.toBreakingFrameFamily BP
      ρ U Q hU hKU hQ hRecover ε hερ hTrace R hR side s (-R) hTrack hNear

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
