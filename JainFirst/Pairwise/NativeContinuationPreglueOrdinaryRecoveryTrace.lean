module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery
public import JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Initial ordinary recovery retaining both boundary traces

UNCOMPILED RESEARCH CANDIDATE. The one canonical recovery Q is chosen
together with all of its global construction certificates, the original
regional first-jet estimate, and one ambient boundary radius for both sides.

This strengthens the initial supplier. It does not enrich an arbitrary Q
already selected from the old weaker existential, and it asserts no equality
between independently chosen weak and strong witnesses. The original C,
frame, tube, full tube radius, weight and coordinate definition are unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison (mem_coefficientDomain_of_tube)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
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

variable {P : Floer.StripData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}

/-- Retain the original canonical recovery certificates at their construction
point, before forgetting any of them. The SAME Q supplies the old regional
estimate and reads both original boundary branes into C's original planes.
The new ε is an ambient smallness radius; C.tube.radius is not reduced. -/
theorem exists_originalOrdinary_regionalRecovery_withTrace
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × Ambient → Fibre) (B ε : ℝ),
      0 < ρ ∧ IsOpen U ∧
      range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ⊆ U ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ) ∧
      (∀ q : Square,
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0) ∧
      (∀ (q : Square) (y : Pt),
        ‖ι y - ι ((core u).map q)‖ < ρ →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι y - ι ((core u).map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
        mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
          (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
            ι y - ι ((core u).map q))) = y) ∧
      0 < B ∧ 0 < ε ∧ ε ≤ ρ / 2 ∧
      (∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Pt, e z = ι y - ι (stripMap u.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y) ∧
      (∀ (side : Bool) (s : ℝ) (y : Pt),
        y ∈ (mixedStageBoundaryBrane G φ stage side).support →
        let q : Square := (stripParameter s, if side then chordFinish else chordStart)
        ‖ι y - ι ((core u).map q)‖ < ε →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι y - ι ((core u).map q)) ∈ C.planes side s) := by
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hZero, hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes (core u) C.frame C.tube.radius_pos
  let κ := mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  have hK : IsCompact (range κ) := isCompact_range κ.continuous
  obtain ⟨B, hB, hBound⟩ := exists_regional_fiberDifference_firstJet_bound
    Q U hU hρ hQ (range κ) hK hKU (r := ρ / 2) (A := 2 * ‖C.background‖)
    (half_pos hρ).le (half_lt_self hρ) (by positivity)
  obtain ⟨ε₀, hε₀, _, hTrace⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius
      G φ axes (core u) C.frame C.tube C.compactTube_eq hρ Q hKU
      hQ.continuousOn hZero hRecover
  let ε := min (ρ / 2) ε₀
  have hε : 0 < ε := lt_min (half_pos hρ) hε₀
  have hεhalf : ε ≤ ρ / 2 := min_le_left (ρ / 2) ε₀
  refine ⟨ρ, U, Q, B, ε, hρ, hU, hKU, hQ, hZero, hRecover,
    hB, hε, hεhalf, ?_, ?_⟩
  · intro shift e z hz he hsmall
    let a : Point → Features := fun q ↦ χ (q + (shift, 0))
    have hShift (q : Point) (hq : q ∈ Floer.closedStrip) : q + (shift, 0) ∈ Floer.closedStrip := by
      change q.2 ∈ Icc (0 : ℝ) 1 at hq
      change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
      simpa only [Prod.snd_add, add_zero] using hq
    have hzShift : z + (shift, 0) ∈ Floer.openStrip := by
      change z.2 ∈ Ioo (0 : ℝ) 1 at hz
      change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
      simpa only [Prod.snd_add, add_zero] using hz
    have haOn : ContDiffOn ℝ ∞ a Floer.closedStrip :=
      (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame).comp
        (contDiff_id.add contDiff_const).contDiffOn hShift
    have ha : ContDiffAt ℝ ∞ a z := haOn.contDiffAt (stripClosed_mem_nhds hz)
    have haK : a z ∈ range κ :=
      mem_range_self (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
    have hDa : ‖fderiv ℝ a z‖ ≤ 2 * ‖C.background‖ := by
      have hD : fderiv ℝ a z = fderiv ℝ χ (z + (shift, 0)) :=
        fderiv_comp_add_right (shift, 0)
      rw [hD, ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzShift)]
      exact norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes (core u)
        C.frame C.background C.background_eq (Ioo_subset_Icc_self hzShift)
    have hp : (a z, e z) ∈ U ×ˢ ball (0 : Ambient) ρ :=
      ⟨hKU haK, mem_ball_zero_iff.mpr (hsmall.trans_lt (half_lt_self hρ))⟩
    have hξ : ContDiffAt ℝ ∞ (ordinaryRecoveryCoordinates G φ axes u C Q shift e) z :=
      (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).comp z (ha.prodMk he)
    have hJet := hBound a e z (ha.differentiableAt (by simp))
      (he.differentiableAt (by simp)) haK hsmall hDa
    have hEq : (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) =
        ordinaryRecoveryCoordinates G φ axes u C Q shift e := by
      funext q
      have h0 : Q (a q, 0) = 0 := by
        change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
          (stripParameter (q + (shift, 0)).1, chordParameter (q + (shift, 0)).2), 0) = 0
        exact hZero
          (stripParameter (q + (shift, 0)).1, chordParameter (q + (shift, 0)).2)
      rw [h0, sub_zero]
      rfl
    change ‖(fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ +
      ‖fderiv ℝ (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ ≤ _ at hJet
    rw [hEq] at hJet
    refine ⟨hξ, hJet, fun y hPhysical ↦ ?_⟩
    let q : Square :=
      (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
    have hy : ‖ι y - ι ((core u).map q)‖ < ρ := by
      change ‖ι y - ι (stripMap u.map (z + (shift, 0)))‖ < ρ
      rw [← hPhysical]
      exact hsmall.trans_lt (half_lt_self hρ)
    have hRec := hRecover q y hy
    change Q (κ q, e z) ∈ ball (0 : Fibre) C.tube.radius ∧
      C.tube.tube (z + (shift, 0), Q (κ q, e z)) = y
    rw [hPhysical]
    refine ⟨hRec.1, ?_⟩
    have hPull := C.tube.compactTube_pullback (z + (shift, 0))
      (Q (κ q, ι y - ι ((core u).map q)))
    rw [C.compactTube_eq] at hPull
    exact hPull.symm.trans hRec.2

  · intro side s y hy
    dsimp only
    intro hNear
    exact hTrace side s y hy (hNear.trans_le (min_le_right (ρ / 2) ε₀))

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
