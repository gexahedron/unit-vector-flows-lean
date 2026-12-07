module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverseTrace
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverseCentreBounds
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessPreglueValues
public import JainFirst.Pairwise.OrdinaryStageBaseEndApplication
public import JainFirst.Pairwise.MixedStageStationaryCharts
public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.OrdinaryStagePreglue
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Tube

/-! Uniform central readback on the literal retained ordinary tube.
Both stage branches use the same member's actual simultaneous boundary
chart. The compact inverse is selected before the neck and its physical
target tolerance is uniform on the enlarged fixed central band. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology WithLp
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.StageGluing.Frames
open Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Nonlinear Unconditional.StageGluing.Nonlinear.Lipschitz
open Unconditional.StageGluing.RightInverse.Retained.Middle
open OrdinaryStagePreglue NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL}
  {stage : Finset E} {i middle o : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle o} {v : Strip (P.data stage) i middle} {δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Pt" => (Dart E → UnitSphere)
set_option quotPrecheck false in
local notation "Ω" => (Floer.closedStrip ∩ {z : Point | |z.1| ≤ 2})

/-- The selected middle chord has its literal simultaneous boundary
chart also at the empty stage. No additional boundary geometry is assumed. -/
theorem nonempty_original_middle_chart : Nonempty (ChartAt G φ P stage middle) := by
  by_cases hs : stage = ∅
  · subst stage
    obtain ⟨ψ,hx,Q₀,Q₁,hzero,hframe,h₀,h₁⟩ :=
      exists_normalized_mixedStageChordChart G φ (OrdinaryStageBase.baseStage_nondegeneratePair G φ P) middle
    exact ⟨⟨ψ,hx,Q₀,Q₁,hzero,hframe,h₀,h₁⟩⟩
  · exact ⟨selectedChart G φ P hs middle⟩

/-- Uniform small smooth coordinates for the exact retained original
tube, on the full width-two middle band and in its literal trace planes. -/
theorem exists_retained_middle_readback
    {hw : StageWeight G φ P δ} (W : RetainedFrames G φ hw u v) :
    ∀ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ L : ℝ,
      ∀ R : NeckRay W, L ≤ R.val → ∀ w : Strip (P.data stage) i o,
        (∀ z ∈ Ω, dist (stripMap w.map z) (stripMap (W.restored R.val R.property).map z) < η) →
        ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ Ω ∧
          (∀ z ∈ Ω, ‖ξ z‖ < min r W.radius ∧
            (W.restored R.val R.property).coefficientSection.tube.tube (z,ξ z) = stripMap w.map z) ∧
          ∀ j s, (s,if j then 1 else 0) ∈ ({z : Point | |z.1| ≤ 2} : Set Point) →
            ξ (s,if j then 1 else 0) ∈ literalPlanes W R j s := by
  intro r hr
  let c : ChartAt G φ P stage middle := Classical.choice nonempty_original_middle_chart
  let r₀ := min r W.radius
  have hr₀ : 0 < r₀ := lt_min hr W.radius_pos
  obtain ⟨η₀,hη₀,U,hU,hClass,η,hη,Q,hQ,hQ₀,hInv⟩ :=
    exists_original_middle_chart_inverse G φ c.chart c.center_mem W.frames.bound hr₀
  obtain ⟨σ,hσ,hClose⟩ := exists_middle_physical_chart_tolerance c.chart c.center_mem hη
  let ε := min η₀ σ / 2
  have hε : 0 < ε := half_pos (lt_min hη₀ hσ)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (OriginalConstruction.eventually_enlarged_middle_values u v hε)
  refine ⟨σ,hσ,L,fun R hR w hNear ↦ ?_⟩
  let B := W.restored R.val R.property
  let M := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  let N := MixedStageCompatibleCoreMap.ofStrip G w
  let a := actualParam G B.auxiliaryAxes M B.transport
  let p := stripMap (M.straightened B.auxiliaryAxes)
  let y := stripMap (N.straightened B.auxiliaryAxes)
  let d := fun z : Point ↦ c.chart (y z) - c.chart (p z)
  let ξ := fun z : Point ↦ Q (a z,d z)
  have hFramed := W.restored_framed R.val R.property
  have hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian := by
    rw [hFramed.1]
    exact W.hamiltonian_eq
  have hDist (z : Point) : dist (y z) (p z) = dist (stripMap w.map z) (stripMap B.map z) := by
    change dist (chordFlow (mixedStageRoundData B.auxiliaryAxes) (chordParameter z.2 : ℝ) 0 (stripMap w.map z))
      (chordFlow (mixedStageRoundData B.auxiliaryAxes) (chordParameter z.2 : ℝ) 0 (stripMap B.map z)) = _
    exact (isometry_original_height_flow rfl (chordParameter z.2 : ℝ) 0).dist_eq _ _
  have hCenter (z : Point) (hz : z ∈ Ω) :
      dist (p z) (middle.val chordStart) < ε := by
    rw [show p z = stripMap (M.straightened B.auxiliaryAxes) z from rfl,
      original_straightened_middle_distance B hH hz.1]
    exact hL R.val hR B.map B.construction z.1 hz.2 (chordParameter z.2)
  have hData (z : Point) (hz : z ∈ Ω) :
      a z ∈ U ∧ p z ∈ c.chart.source ∧ y z ∈ c.chart.source ∧ d z ∈ ball (0 : Fibre) η := by
    have hε₀ : ε ≤ η₀ := (half_le_self (lt_min hη₀ hσ).le).trans (min_le_left _ _)
    have hεσ : ε ≤ σ := (half_le_self (lt_min hη₀ hσ).le).trans (min_le_right _ _)
    have hRaw : ‖(fun e ↦ ofLp (p z e : Vec3)) - rawPoint (middle.val chordStart)‖ ≤ η₀ :=
      (norm_rawPoint_sub_le _ _).trans ((hCenter z hz).le.trans hε₀)
    have ha : a z ∈ U := actualParam_mem_middle_inverse_domain G φ M B.transport B.coefficientSection
      hClass hz.1 (hFramed.2.2 z hz.1) hRaw
    obtain ⟨hp,hy,hd⟩ := hClose (p z) (y z) ((hCenter z hz).trans_le hεσ)
      (by rw [hDist]; exact hNear z hz)
    exact ⟨ha,hp,hy,mem_ball_zero_iff.mpr hd⟩
  have hA : ContDiffOn ℝ ∞ a Ω :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G B.auxiliaryAxes M B.transport).prodMk
      contDiffOn_const).mono inter_subset_left
  have hP : ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞ p Ω :=
    (M.straightened_smooth B.auxiliaryAxes).mono inter_subset_left
  have hY : ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞ y Ω :=
    (N.straightened_smooth B.auxiliaryAxes).mono inter_subset_left
  have hPC : ContDiffOn ℝ ∞ (fun z ↦ c.chart (p z)) Ω :=
    (c.chart.contMDiffOn.comp hP (fun z hz ↦ (hData z hz).2.1)).contDiffOn
  have hYC : ContDiffOn ℝ ∞ (fun z ↦ c.chart (y z)) Ω :=
    (c.chart.contMDiffOn.comp hY (fun z hz ↦ (hData z hz).2.2.1)).contDiffOn
  have hξ : ContDiffOn ℝ ∞ ξ Ω :=
    hQ.comp (hA.prodMk (hYC.sub hPC)) (fun z hz ↦ ⟨(hData z hz).1,(hData z hz).2.2.2⟩)
  refine ⟨ξ,hξ,fun z hz ↦ ?_,fun j s hs ↦ ?_⟩
  · have H := hInv (a z) (hData z hz).1 (d z) (hData z hz).2.2.2
    refine ⟨H.1,?_⟩
    have he : chartFamily G φ c.chart (a z,ξ z) = c.chart (y z) := by
      have he := H.2.2
      rw [chartFamily_actual_zero] at he
      simpa only [d,ξ,p,add_sub_cancel] using he
    have hpEq : sphereProductNormalize (Dart E) (paramAmbient G φ 0 (a z,ξ z)) = y z :=
      c.chart.toOpenPartialHomeomorph.injOn H.2.1.2 (hData z hz).2.2.1 he
    have hUndo := original_tube_undo_eq_parameter G φ M B.transport B.coefficientSection hH hz.1 (ξ z)
    rw [show actualParam G B.auxiliaryAxes M B.transport z = a z from rfl,hpEq] at hUndo
    have hYread : y z = chordFlow (P.data stage) z.2 0 (stripMap w.map z) := by
      change chordFlow (mixedStageRoundData B.auxiliaryAxes) (chordParameter z.2 : ℝ) 0 (stripMap w.map z) = _
      rw [← mixedStageCompatibleCore_chordFlow_eq B.auxiliaryAxes hH,
        congrArg Subtype.val (projIcc_of_mem zero_le_one hz.1)]
    rw [hYread] at hUndo
    exact (isometry_original_height_flow hH z.2 0).injective hUndo
  · let z : Point := (s,if j then 1 else 0)
    have hz : z ∈ Ω := ⟨by cases j <;> simp [z,Floer.closedStrip],hs⟩
    have hy : y z ∈ (if j then chordFlow (P.data stage) 0 1 ⁻¹' edgeStage stage else G.vertexConstraint) := by
      cases j
      · simpa only [y,z,Bool.false_eq_true,ite_false,stripMap,
          show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one chordStart.property] using
          N.straightened_atLower B.auxiliaryAxes (stripParameter s)
      · rw [mixedStageCompatibleCore_chordFlow_eq B.auxiliaryAxes hH]
        simpa only [y,z,ite_true,stripMap,
          show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one chordFinish.property] using
          N.straightened_atUpper B.auxiliaryAxes (stripParameter s)
    exact original_middle_inverse_mem_trace B hH c.chart c.lowerPlane c.upperPlane c.lower_image c.upper_image
      j s U hη ((min_le_right r W.radius).trans hFramed.2.1) Q hQ hQ₀ hInv (y z) hy
      (hData z hz).2.2.1 (hData z hz).1 (hData z hz).2.2.2

end JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.nonempty_original_middle_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.nonempty_original_middle_chart
/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_retained_middle_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_retained_middle_readback
