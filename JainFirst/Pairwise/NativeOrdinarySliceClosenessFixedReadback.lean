module

public import JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
public import JainFirst.Unconditional.SelectedEndJets.Interfaces
public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Native.StripAnalysis.DecayingMembership
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic

public import JainFirst.Pairwise.OrdinaryStagePreglueSection

/-! Geometric readback into the literal coefficient tube of a fixed
ordinary preglue. The centre need not solve the equation. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance inverseCoverageExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


/-- For a fixed retained coefficient tube with a possibly nonsolution
centre, native-close physical strips have smooth original coordinates,
both true edge traces, and a pointwise weighted jet readback bound.
The radius furnished here is for this fixed tube. -/
theorem exists_coefficient_original_coordinate_readback
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes)) {δ : ℝ}
    (C : CoefficientSection G φ axes m T A δ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ K : ℝ, ∀ v : Strip A i o,
      (∀ q : Square, ‖ι (v.map q) - ι (m.map q)‖ < ε) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
        (∀ s, ξ (s,0) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T false s ∧
          ξ (s,1) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T true s) ∧
        (∀ z ∈ Floer.closedStrip, ‖ξ z‖ ≤ min η (C.tube.radius/2) ∧
          C.tube.tube (z,ξ z) = stripMap v.map z ∧
          ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ
            (fun x ↦ ι (stripMap v.map x) - ι (stripMap m.map x)) z‖) := by
  let r := min η (C.tube.radius/2)
  have hr : 0 < r := lt_min hη (half_pos C.tube.radius_pos)
  have hrHalf : r ≤ C.tube.radius/2 := min_le_right _ _
  let a := mixedStageCompatibleCoreSpatialFeatures G axes m T
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  obtain ⟨ρ,U,Q,hρ,hU,hKU,hQ,hzero,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m T hr
  have hWide (q : Square) (y : Pt) (hy : ‖ι y - ι (m.map q)‖ < ρ) :
      Q (a q, ι y - ι (m.map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
      mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
        (q,Q (a q, ι y - ι (m.map q))) = y :=
    ⟨ball_subset_ball (half_le_self C.tube.radius_pos.le) (ball_subset_ball hrHalf (hRecover q y hy).1),
      (hRecover q y hy).2⟩
  obtain ⟨ε,hε,_,hTrace⟩ := exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius
    G φ axes m T C.tube C.compactTube_eq hρ Q hKU hQ.continuousOn hzero hWide
  obtain ⟨K,_,hCoord⟩ := exists_stripCoordinateJet_bound hU
    (isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes m T).continuous) hKU hρ
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T)
    (fun z _ ↦ mem_range_self (stripParameter z.1,chordParameter z.2))
    (show 0 ≤ 2 * ‖C.background‖ by positivity)
    (fun _ hz ↦ norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m T
      C.background C.background_eq hz)
    Q hQ (fun z _ ↦ hzero (stripParameter z.1,chordParameter z.2))
  let near := min (ρ/2) ε
  refine ⟨near,lt_min (half_pos hρ) hε,K,fun v hClose ↦ ?_⟩
  let w := MixedStageCompatibleCoreMap.ofStrip G v
  let e (z : Point) := ι (stripMap v.map z) - ι (stripMap m.map z)
  have he : ContDiffOn ℝ ∞ e Floer.closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn v.smooth).contDiffOn).sub
      (((sphereProductInclusion_contMDiff D).comp_contMDiffOn m.smooth).contDiffOn)
  have hClose' (z : Point) : ‖e z‖ < near := hClose (stripParameter z.1,chordParameter z.2)
  let ξ (z : Point) := Q (χ z,e z)
  obtain ⟨hξ,hJetBound⟩ := hCoord e he
    (fun z _ ↦ (hClose' z).le.trans (min_le_left _ _))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes (s : ℝ) : ξ (s,0) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T false s ∧ ξ (s,1) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T true s := by
    have h₀ := hTrace false s (w.map (stripParameter s,chordStart))
      (mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ w false (stripParameter s))
    have h₁ := hTrace true s (w.map (stripParameter s,chordFinish))
      (mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ w true (stripParameter s))
    have h₀' : ‖e (s,0)‖ < ε := by
      apply lt_of_lt_of_le (hClose' (s,0))
      exact min_le_right _ _
    have h₁' : ‖e (s,1)‖ < ε := by
      apply lt_of_lt_of_le (hClose' (s,1))
      exact min_le_right _ _
    constructor
    · change Q (a (stripParameter s,chordParameter 0),e (s,0)) ∈
        mixedStageCompatibleCoreSpatialPlanes G φ axes m T false s
      rw [hp₀]
      change Q (a (stripParameter s,chordStart),
        ι (w.map (stripParameter s,chordStart)) - ι (m.map (stripParameter s,chordStart))) ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m T false s
      apply h₀
      change ‖ι (v.map (stripParameter s,chordStart)) - ι (m.map (stripParameter s,chordStart))‖ < ε
      simpa only [e,stripMap,hp₀] using h₀'
    · change Q (a (stripParameter s,chordParameter 1),e (s,1)) ∈
        mixedStageCompatibleCoreSpatialPlanes G φ axes m T true s
      rw [hp₁]
      change Q (a (stripParameter s,chordFinish),
        ι (w.map (stripParameter s,chordFinish)) - ι (m.map (stripParameter s,chordFinish))) ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m T true s
      apply h₁
      change ‖ι (v.map (stripParameter s,chordFinish)) - ι (m.map (stripParameter s,chordFinish))‖ < ε
      simpa only [e,stripMap,hp₁] using h₁'
  refine ⟨ξ,hξ,hplanes,fun z hz ↦ ?_⟩
  have hh := hRecover (stripParameter z.1,chordParameter z.2) (stripMap v.map z)
    ((hClose' z).trans_le ((min_le_left _ _).trans (half_le_self hρ.le)))
  change ξ z ∈ ball (0 : Fibre) r ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
      ((stripParameter z.1,chordParameter z.2),ξ z) = stripMap v.map z at hh
  rw [← C.compactTube_eq,C.tube.compactTube_pullback] at hh
  exact ⟨(mem_ball_zero_iff.mp hh.1).le,hh.2,hJetBound δ z hz⟩

end JainFirst.Pairwise.OrdinaryStagePreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.exists_coefficient_original_coordinate_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.exists_coefficient_original_coordinate_readback
