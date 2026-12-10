module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhaseReadoutGerm
public import JainFirst.Analysis.BoundedOpenCompositionDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.StripDomain
import all Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The same Q observation on the actual completed source

UNCOMPILED RESEARCH CANDIDATE. The original bounded value reader,
weight, planes, recovery Q and finite readout are retained. Open-domain
superposition gives an actual Banach derivative, with a neighbourhood
uniform on the supplied compact source set. Its point values are the
literal reverse readout on the same recovered field.

This owner does not yet identify the physical phase integral.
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

local instance phaseObservationJetProper :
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


include hρ hU hKU hQ hRecover in
/-- On a fixed compact set of genuine ordinary collar points, the
literal Q observation is differentiable on the original completed
source. The common neighbourhood and actual reverse-frame derivative
are derived from the original data, not assumed. -/
theorem exists_originalPhase_compact_recovery_observation
    (A : FixedCoefficients incl F) {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (S : Set Point) (hS : IsCompact S)
    (hStrip : S ⊆ Floer.closedStrip)
    (hPoint : ∀ w ∈ S, stripMap centre (w - (shift, 0)) = stripMap u.map w) :
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift
      (fun q ↦ ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0))))
    ∃ (Θ : StripW1p δ W.planes 4 → (S →ᵇ Fibre))
      (DΘ : StripW1p δ W.planes 4 →L[ℝ] (S →ᵇ Fibre)),
      HasFDerivAt Θ DΘ 0 ∧ Θ 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : StripW1p δ W.planes 4), ∀ w : S,
        Θ x w = Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame w.val,
          A.readout (stripMap W.features (w.val - (shift, 0)),
            W.tube.fullBoundedValue x (w.val - (shift, 0))) - ι (stripMap u.map w.val)) ∧
        ‖A.readout (stripMap W.features (w.val - (shift, 0)),
            W.tube.fullBoundedValue x (w.val - (shift, 0))) - ι (stripMap u.map w.val)‖ < ρ) ∧
      ∀ (x : StripW1p δ W.planes 4) (w : S),
        DΘ x w = preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
          (w.val - (shift, 0)) (W.tube.fullBoundedValue x (w.val - (shift, 0))) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let State := StripW1p δ W.planes 4
  let Back := Features × (F × Ambient)
  let Feature := Back × Fibre
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift
    (fun q ↦ ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0))))
  let position : C(S, Point) := ⟨Subtype.val, continuous_subtype_val⟩
  let shifted : C(S, Point) :=
    ⟨fun w ↦ w.val - (shift, 0), continuous_subtype_val.sub continuous_const⟩
  let read : State →L[ℝ] (S →ᵇ Fibre) :=
    (BoundedContinuousFunction.compContinuousCLM Fibre ℝ shifted).comp W.tube.fullBoundedValue
  have hχ : Continuous χ := by
    change Continuous (stripMap (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame))
    exact SpatialStripTube.continuous_stripMap _
  have hFeature0 : Continuous (fun w : S ↦
      ((χ w.val, (stripMap W.features (w.val - (shift, 0)), ι (stripMap u.map w.val))),
        (0 : Fibre))) :=
    ((hχ.comp position.continuous).prodMk
      (((SpatialStripTube.continuous_stripMap W.features).comp shifted.continuous).prodMk
        ((sphereProductInclusion_contMDiff D).continuous.comp
          ((SpatialStripTube.continuous_stripMap u.map).comp position.continuous)))).prodMk
      continuous_const
  let f₀ : S →ᵇ Feature := BoundedContinuousFunction.mkOfCompact
    ⟨fun w ↦ ((χ w.val, (stripMap W.features (w.val - (shift, 0)),
      ι (stripMap u.map w.val))), (0 : Fibre)), hFeature0⟩
  let insert : Fibre →L[ℝ] Feature := ContinuousLinearMap.inr ℝ Back Fibre
  let variation : State →L[ℝ] (S →ᵇ Feature) :=
    (insert.compLeftContinuousBounded S).comp read
  let feature (x : State) : S →ᵇ Feature := f₀ + variation x
  have hfeature0 : feature (0 : State) = f₀ := by simp only [feature, map_zero, add_zero]
  have hfeatureD : HasFDerivAt feature variation (0 : State) :=
    variation.hasFDerivAt.const_add f₀
  have hfeature_apply (x : State) (w : S) :
      feature x w = ((χ w.val,
        (stripMap W.features (w.val - (shift, 0)), ι (stripMap u.map w.val))),
          W.tube.fullBoundedValue x (w.val - (shift, 0))) := by
    change ((χ w.val, (stripMap W.features (w.val - (shift, 0)),
      ι (stripMap u.map w.val))), (0 : Fibre)) +
      ((0 : Back), W.tube.fullBoundedValue x (w.val - (shift, 0))) = _
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  let toQ : Feature → Features × Ambient := fun p ↦
    (p.1.1, A.readout (p.1.2.1, p.2) - p.1.2.2)
  let Ω : Set Feature := toQ ⁻¹' (U ×ˢ ball (0 : Ambient) ρ)
  let finiteQ : Feature → Fibre := fun p ↦ Q (toQ p)
  have htoQ : ContDiff ℝ ∞ toQ :=
    contDiff_fst.fst.prodMk
      ((A.readout_smooth.comp (contDiff_fst.snd.fst.prodMk contDiff_snd)).sub
        contDiff_fst.snd.snd)
  have hΩ : IsOpen Ω := (hU.prod isOpen_ball).preimage htoQ.continuous
  have htoQOn : ContDiffOn ℝ ∞ toQ Ω := htoQ.contDiffOn
  have htoQRange : MapsTo toQ Ω (U ×ˢ ball (0 : Ambient) ρ) := fun _ h ↦ h
  have hfiniteQ : ContDiffOn ℝ ∞ finiteQ Ω := hQ.comp htoQOn htoQRange
  have hClosed (w : S) : w.val - (shift, 0) ∈ Floer.closedStrip := by
    have hw := hStrip w.property
    change w.val.2 ∈ Icc (0 : ℝ) 1 at hw
    change (w.val - (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub, sub_zero] using hw
  have hCentreZero (w : S) :
      A.readout (stripMap W.features (w.val - (shift, 0)), 0) = ι (stripMap u.map w.val) := by
    have hW := W.tube.stripMap_eq_tube_fullBoundedValue W.tube.zero_mem_region (hClosed w)
    rw [_root_.map_zero] at hW
    change stripMap (W.tube.map 0) (w.val - (shift, 0)) =
      W.tube.tube (w.val - (shift, 0), 0) at hW
    rw [W.centre_map] at hW
    have hA := W.readout_tube (w.val - (shift, 0)) (hClosed w) 0 (mem_ball_self A.radius_pos)
    have hA' : A.readout (stripMap W.features (w.val - (shift, 0)), 0) =
        ι (W.tube.tube (w.val - (shift, 0), 0)) := by
      simpa only [cobordismFixedBoundary_sphereProductInclusion,
        SmoothEmbedding.coe_ofIsSmoothEmbedding] using hA
    exact hA'.trans (congrArg ι (hW.symm.trans (hPoint w.val w.property)))
  have hΩ0 (w : S) : f₀ w ∈ Ω := by
    change (χ w.val, A.readout (stripMap W.features (w.val - (shift, 0)), 0) -
      ι (stripMap u.map w.val)) ∈ U ×ˢ ball (0 : Ambient) ρ
    rw [hCentreZero w, sub_self]
    exact ⟨hKU (mem_range_self (stripParameter w.val.1, chordParameter w.val.2)),
      mem_ball_self hρ⟩
  have hf₀ : f₀ ∈ boundedCompositionDomain Ω := by
    change closure (range f₀) ⊆ Ω
    rw [(isCompact_range f₀.continuous).isClosed.closure_eq]
    rintro _ ⟨w, rfl⟩
    exact hΩ0 w
  obtain ⟨Φ, hΦ, hComp⟩ := hasFDerivAt_boundedOpenComposition hΩ hfiniteQ f₀ hf₀
  let Θ (x : State) : S →ᵇ Fibre :=
    boundedOpenComposition finiteQ Ω hfiniteQ.continuousOn (feature x)
  let DΘ : State →L[ℝ] (S →ᵇ Fibre) :=
    (BoundedContinuousFunction.applyCLM Φ).comp variation
  have hComp0 : HasFDerivAt (boundedOpenComposition finiteQ Ω hfiniteQ.continuousOn)
      (BoundedContinuousFunction.applyCLM Φ) (feature (0 : State)) := by
    rw [hfeature0]
    exact hComp
  have hΘ : HasFDerivAt Θ DΘ (0 : State) := hComp0.comp 0 hfeatureD
  have hΘ0 : Θ (0 : State) = 0 := by
    apply BoundedContinuousFunction.ext
    intro w
    change boundedOpenComposition finiteQ Ω hfiniteQ.continuousOn (feature 0) w = 0
    rw [hfeature0, boundedOpenComposition_apply finiteQ Ω hfiniteQ.continuousOn hf₀]
    change Q (χ w.val, A.readout (stripMap W.features (w.val - (shift, 0)), 0) -
      ι (stripMap u.map w.val)) = 0
    rw [hCentreZero w, sub_self]
    exact ordinaryRecovery_zero_of_canonical_certificate G φ axes u C ρ Q hρ hRecover w.val
  have hAdmissible : ∀ᶠ x in 𝓝 (0 : State), feature x ∈ boundedCompositionDomain Ω :=
    hfeatureD.continuousAt.eventually ((isOpen_boundedCompositionDomain hΩ).mem_nhds
      (hfeature0.symm ▸ hf₀))
  refine ⟨Θ, DΘ, hΘ, hΘ0, ?_, ?_⟩
  · filter_upwards [hAdmissible] with x hx
    intro w
    have hp : feature x w ∈ Ω := hx (subset_closure (mem_range_self w))
    have hValue := boundedOpenComposition_apply finiteQ Ω hfiniteQ.continuousOn hx w
    refine ⟨?_, ?_⟩
    · change boundedOpenComposition finiteQ Ω hfiniteQ.continuousOn (feature x) w = _
      rw [hValue, hfeature_apply]
      rfl
    · change toQ (feature x w) ∈ U ×ˢ ball (0 : Ambient) ρ at hp
      rw [hfeature_apply] at hp
      exact mem_ball_zero_iff.mp hp.2
  · intro x w
    let z : Point := w.val - (shift, 0)
    have hPointz : stripMap centre z = stripMap u.map (z + (shift, 0)) := by
      simpa only [z, sub_add_cancel] using hPoint w.val w.property
    obtain ⟨_, _, hDf, _⟩ := ordinaryPhaseFibreRecovery_firstDerivative
      G φ axes u C ρ U Q hρ hU hKU hQ hRecover A W shift (hClosed w) hPointz
    have hInsert_apply (v : Fibre) :
        f₀ w + insert v = ((χ w.val,
          (stripMap W.features (w.val - (shift, 0)), ι (stripMap u.map w.val))), v) := by
      change ((χ w.val, (stripMap W.features (w.val - (shift, 0)),
        ι (stripMap u.map w.val))), (0 : Fibre)) + ((0 : Back), v) = _
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    have hfibreEq : (fun v : Fibre ↦ finiteQ (f₀ w + insert v)) =
        ordinaryPhaseFibreRecovery G φ axes u C Q A W shift z := by
      funext v
      rw [hInsert_apply]
      change Q (χ w.val, A.readout (stripMap W.features z, v) - ι (stripMap u.map w.val)) =
        Q (χ (z + (shift, 0)),
          A.readout (stripMap W.features z, v) - ι (stripMap u.map (z + (shift, 0))))
      simp only [z, sub_add_cancel]
    have hInsertD : HasFDerivAt (fun v : Fibre ↦ f₀ w + insert v) insert 0 :=
      insert.hasFDerivAt.const_add (f₀ w)
    have hGD : HasFDerivAt finiteQ (fderiv ℝ finiteQ (f₀ w)) (f₀ w + insert 0) := by
      rw [map_zero, add_zero]
      exact ((hfiniteQ.contDiffAt (hΩ.mem_nhds (hΩ0 w))).differentiableAt (by simp)).hasFDerivAt
    have hChain : HasFDerivAt (fun v : Fibre ↦ finiteQ (f₀ w + insert v))
        ((fderiv ℝ finiteQ (f₀ w)).comp insert) 0 := hGD.comp 0 hInsertD
    have hDN : (fderiv ℝ finiteQ (f₀ w)).comp insert =
        preglueToOrdinaryOffCentreReadout G φ axes u A C W shift
          (fun _ : Point ↦ (0 : Fibre)) z := by
      rw [← hChain.fderiv, hfibreEq]
      exact hDf.fderiv
    have hξzero : ξ z = 0 := by
      change Q (χ (z + (shift, 0)),
        ι (stripMap centre z) - ι (stripMap u.map (z + (shift, 0)))) = 0
      rw [hPointz, sub_self]
      exact ordinaryRecovery_zero_of_canonical_certificate
        G φ axes u C ρ Q hρ hRecover (z + (shift, 0))
    have hN : preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z =
        preglueToOrdinaryOffCentreReadout G φ axes u A C W shift
          (fun _ : Point ↦ (0 : Fibre)) z := by
      simp only [preglueToOrdinaryOffCentreReadout, hξzero]
    change Φ w (insert (read x w)) =
      preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z (read x w)
    rw [hΦ, hN]
    exact DFunLike.congr_fun hDN (read x w)

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
