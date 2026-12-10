module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripTrace
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
public import JainFirst.Native.StripAnalysis.StripChartLocalInverse
public import JainFirst.Unconditional.SelectedSection.Planes
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Local frame inverses for the same original ordinary recovery

UNCOMPILED RESEARCH CANDIDATE. No new recovery or chart is selected.
The exact global certificates of the retained Q imply smoothness on
the closed strip inside its actual ambient-smallness patch, physical
readback, and inverse identities for the literal off-centre frame fields.
On the strip interior the inverse identities hold in a neighborhood,
so the full three-slot first-jet fields are inverse as well.

The off-centre ordinary boundary tangent statement is pointwise at the
original tube coordinate. It does not assert that arbitrary preglue
brane presentations have the same tangent merely because their
supports are equal.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
  (mem_coefficientDomain_of_tube)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.Native.StripAnalysis (stripFibreJetField_leftInverse_of_eventually)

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
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance recoveryFrameJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

private theorem recoveryFrame_stripMap_continuous (m : C(Square, Pt)) :
    Continuous (stripMap m) :=
  m.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

variable {P : StripData σ} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Strip P i o) {δ : ℝ}
  {K : ContinuationData σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}
  {input output : C(ChordInterval, Pt)}
  (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
  {centre : C(Square, Pt)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

section SameRecovery

variable (ρ : ℝ) (U : Set Features) (Q : Features × Ambient → Fibre)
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
  (shift : ℝ)

local notation "e" => (fun z : Point ↦
  ι (stripMap centre z) - ι (stripMap u.map (z + (shift, 0))))
local notation "ξ" => ordinaryRecoveryCoordinates G φ axes u C Q shift e
local notation "Ω" => {z : Point | ‖e z‖ < ρ}
local notation "M" => ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
local notation "N" => preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ

include hKU hQ hRecover in
/-- The global certificates already retained by the same initial Q give
an actual open patch, closed-strip smoothness, original-radius readback,
and the two neighborhood and complete first-jet inverse identities.
No local inverse, differentiability, or frame identity is assumed. -/
theorem originalOrdinary_recovery_readout_local :
    IsOpen Ω ∧
      ContDiffOn ℝ ∞ ξ (Ω ∩ Floer.closedStrip) ∧
      ContDiffOn ℝ ∞ M (Ω ∩ Floer.closedStrip) ∧
      ContDiffOn ℝ ∞ N (Ω ∩ Floer.closedStrip) ∧
      (∀ z ∈ Ω,
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          C.tube.tube (z + (shift, 0), ξ z) = stripMap centre z) ∧
      (∀ z ∈ Ω ∩ Floer.closedStrip, LeftInverse (N z) (M z) ∧ LeftInverse (M z) (N z)) ∧
      (∀ z ∈ Ω ∩ Floer.openStrip,
        (∀ᶠ q in 𝓝 z, LeftInverse (N q) (M q) ∧ LeftInverse (M q) (N q)) ∧
        LeftInverse (stripFibreJetField N z) (stripFibreJetField M z) ∧
        LeftInverse (stripFibreJetField M z) (stripFibreJetField N z)) := by
  have hContinuous : Continuous e :=
    ((sphereProductInclusion_contMDiff D).continuous.comp
      (recoveryFrame_stripMap_continuous centre)).sub
      (((sphereProductInclusion_contMDiff D).continuous.comp
        (recoveryFrame_stripMap_continuous u.map)).comp
          (continuous_id.add continuous_const))
  have hOpen : IsOpen Ω := isOpen_Iio.preimage hContinuous.norm
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  have hCentre : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap centre) Floer.closedStrip := by
    rw [← W.centre_map]
    exact W.tube.map_smooth_on_core W.tube.zero_mem_core
  have hPreAmbient : ContDiffOn ℝ ∞ (ι ∘ stripMap centre) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hCentre).contDiffOn
  have hOrdAmbient : ContDiffOn ℝ ∞ (ι ∘ stripMap u.map) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have he : ContDiffOn ℝ ∞ e Floer.closedStrip := by
    simpa only [Function.comp_def] using
      hPreAmbient.sub
        (hOrdAmbient.comp (contDiff_id.add contDiff_const).contDiffOn hShift)
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  have hχ : ContDiffOn ℝ ∞ (fun z ↦ χ (z + (shift, 0))) Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame).comp
      (contDiff_id.add contDiff_const).contDiffOn hShift
  have hFeature (z : Point) : χ (z + (shift, 0)) ∈ U :=
    hKU (mem_range_self
      (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2))
  have hRecoveryRange : MapsTo (fun z : Point ↦ (χ (z + (shift, 0)), e z))
      (Ω ∩ Floer.closedStrip) (U ×ˢ ball (0 : Ambient) ρ) := by
    intro z hz
    exact ⟨hFeature z, mem_ball_zero_iff.mpr hz.1⟩
  have hξ : ContDiffOn ℝ ∞ ξ (Ω ∩ Floer.closedStrip) :=
    hQ.comp ((hχ.mono inter_subset_right).prodMk (he.mono inter_subset_right)) hRecoveryRange
  have hRead (z : Point) (hz : z ∈ Ω) :
      ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
        C.tube.tube (z + (shift, 0), ξ z) = stripMap centre z := by
    let q : Square :=
      (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
    have hNear : ‖ι (stripMap centre z) - ι ((core u).map q)‖ < ρ := hz
    have h := hRecover q (stripMap centre z) hNear
    change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, e z)
        ∈ ball (0 : Fibre) C.tube.radius ∧
      C.tube.tube (z + (shift, 0),
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, e z)) =
          stripMap centre z
    refine ⟨h.1, ?_⟩
    rw [← C.tube.compactTube_pullback, C.compactTube_eq]
    exact h.2
  let V₀ := fun z : Point ↦ fiberDerivative A.readout (stripMap W.features z, (0 : Fibre))
  have hV₀ : ContDiffOn ℝ ∞ V₀ Floer.closedStrip :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).comp_contDiffOn
      (W.features_smooth.prodMk contDiffOn_const)
  have hV₀Range : MapsTo V₀ Floer.closedStrip {L : Fibre →L[ℝ] Ambient | Injective L} := by
    intro z hz
    exact A.readout_injective _ (W.features_mem (stripParameter z.1, chordParameter z.2))
  have hPreReader : ContDiffOn ℝ ∞
      (fun z ↦ cobordismFixedBoundary_smoothLeftInverse (V₀ z)) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV₀ hV₀Range
  have hPair : ContDiffOn ℝ ∞ (fun z : Point ↦ (χ (z + (shift, 0)), ξ z))
      (Ω ∩ Floer.closedStrip) := (hχ.mono inter_subset_right).prodMk hξ
  have hOrdRange : MapsTo (fun z : Point ↦ (χ (z + (shift, 0)), ξ z))
      (Ω ∩ Floer.closedStrip) (mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)) := by
    intro z hz
    exact mem_coefficientDomain_of_tube G φ axes (core u) C.frame C.tube
      C.compactTube_eq (z + (shift, 0)) (ξ z) (hRead z hz.1).1
  have hOrdReader : ContDiffOn ℝ ∞
      (fun z ↦ mixedStageCompatibleCoreSpatialRead G φ axes (core u)
        (χ (z + (shift, 0)), ξ z)) (Ω ∩ Floer.closedStrip) :=
    (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes (core u)).comp hPair hOrdRange
  have hM : ContDiffOn ℝ ∞ M (Ω ∩ Floer.closedStrip) :=
    (hPreReader.mono inter_subset_right).clm_comp
      ((contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes (core u)).comp_contDiffOn hPair)
  have hN : ContDiffOn ℝ ∞ N (Ω ∩ Floer.closedStrip) :=
    hOrdReader.clm_comp (hV₀.mono inter_subset_right)
  have hInverse (z : Point) (hz : z ∈ Ω ∩ Floer.closedStrip) :
      LeftInverse (N z) (M z) ∧ LeftInverse (M z) (N z) :=
    ⟨fun v ↦ (ordinaryOffCentreReadout_inverse G φ axes u A C W shift ξ hz.2
        (hRead z hz.1).1 (hRead z hz.1).2 v).1,
      fun v ↦ (ordinaryOffCentreReadout_inverse G φ axes u A C W shift ξ hz.2
        (hRead z hz.1).1 (hRead z hz.1).2 v).2⟩
  refine ⟨hOpen, hξ, hM, hN, hRead, hInverse, ?_⟩
  intro z hz
  have hNeighborhood : Ω ∩ Floer.closedStrip ∈ 𝓝 z :=
    inter_mem (hOpen.mem_nhds hz.1) (stripClosed_mem_nhds hz.2)
  have hMA : DifferentiableAt ℝ M z :=
    (hM.contDiffAt hNeighborhood).differentiableAt (by simp)
  have hNA : DifferentiableAt ℝ N z :=
    (hN.contDiffAt hNeighborhood).differentiableAt (by simp)
  have hInverseNear : ∀ᶠ q in 𝓝 z,
      LeftInverse (N q) (M q) ∧ LeftInverse (M q) (N q) :=
    hNeighborhood.mono fun q hq ↦ hInverse q hq
  exact ⟨hInverseNear,
    stripFibreJetField_leftInverse_of_eventually hMA hNA
      (hInverseNear.mono fun _ h ↦ h.1),
    stripFibreJetField_leftInverse_of_eventually hNA hMA
      (hInverseNear.mono fun _ h ↦ h.2)⟩

end SameRecovery

/-- At an arbitrary original-ball coordinate lying in the original
ordinary trace plane, the literal off-centre tube frame reads exactly
the corresponding named brane tangent. No completed global state or
replacement ordinary chart is needed. -/
theorem originalOrdinary_tubeFrame_boundary_plane
    (side : Bool) (s : ℝ) (x : Fibre)
    (hxPlane : x ∈ C.planes side s) (hxBall : x ∈ ball (0 : Fibre) C.tube.radius)
    (v : Fibre) :
    C.tube.tube_frame (s, if side then 1 else 0) x hxBall v ∈ C.planes side s ↔
      (mixedStageBoundaryBrane G φ stage side).TangentAt
        (C.tube.tube ((s, if side then 1 else 0), x)) v := by
  let z : Point := (s, if side then 1 else 0)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  let f : Fibre → Pt := fun y ↦ C.tube.tube (z, y)
  have hf : ContMDiffOn 𝓘(ℝ, Fibre) Iₛ ∞ f (ball 0 C.tube.radius) :=
    C.tube.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
      (fun _ hy ↦ ⟨hz, hy⟩)
  let Br := mixedStageBoundaryBrane G φ stage side
  have hBr := mixedStageBoundaryBrane_valid G φ stage side
  let _ : IsManifold Br.model ∞ Br.carrier := hBr.1
  let _ : Br.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
  have hq : (stripParameter z.1, chordParameter z.2) =
      (stripParameter s, if side then chordFinish else chordStart) := by
    refine Prod.ext rfl ?_
    cases side
    · exact projIcc_of_mem _ chordStart.property
    · exact projIcc_of_mem _ chordFinish.property
  have hImage : ∀ y ∈ (C.planes side s : Set Fibre) ∩ ball 0 C.tube.radius,
      f y ∈ Br.support := by
    intro y hy
    change C.tube.tube (z, y) ∈ Br.support
    rw [← C.tube.compactTube_pullback, C.compactTube_eq, hq]
    exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes (core u) C.frame
      side s y hy.1
  let L : Fibre ≃L[ℝ] TangentSpace Iₛ (f x) := (C.tube.tube_frame z x hxBall).symm
  have hL : L.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ f x :=
    ContinuousLinearMap.ext fun a ↦ C.tube.tube_frame_symm z x hxBall a
  exact spatialFiberBoundary_tangentAt Br hBr.2.1.isSmoothEmbedding f (C.planes side s)
    C.tube.radius hf hImage
    (mixedStageCompatibleCoreSpatialPlanes_finrank G φ axes (core u) C.frame side s)
    hxPlane hxBall L hL v

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
