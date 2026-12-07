module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverseCompact
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorPathTraces
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.NativeInterface.V2.Data

/-! True original trace membership for the compact middle inverse.
The path is the same inverse of an affine segment in the fixed Darboux
trace plane, so no alternate inverse or trace chart is selected. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology WithLp
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL}
  {stage : Finset E} {i middle o : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle o} {v : Strip (P.data stage) i middle} {R δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Dir" => (Fibre →L[ℝ] (Dart E → Fin 3 → ℝ))
local notation "Params" => (Features × Dir)
local notation "Pt" => (Dart E → UnitSphere)
local notation "Chart" => PartialDiffeomorph (sphereProductModel (Dart E)) 𝓘(ℝ,Fibre) Pt Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The middle inverse of the original restored tube preserves the exact
original trace. The affine target path lies in the same fixed Darboux
plane and is followed through the same smooth compact inverse Q. -/
theorem original_middle_inverse_mem_trace
    (B : RestoredPreglue G φ P u v R δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    (ψ : Chart) (Q₀ Q₁ : Submodule ℝ Fibre)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P.data stage) 0 1 ⁻¹' edgeStage stage) Q₁)
    (j : Bool) (s : ℝ)
    (U : Set Params) {η r : ℝ} (hη : 0 < η) (hr : r ≤ B.coefficientSection.tube.radius)
    (Q : Params × Fibre → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Fibre) η))
    (hQ₀ : ∀ a ∈ U, Q (a,0) = 0)
    (hQInv : ∀ a ∈ U, ∀ d ∈ ball (0 : Fibre) η,
      ‖Q (a,d)‖ < r ∧ (a,Q (a,d)) ∈ chartFamilyDomain G φ ψ ∧
        chartFamily G φ ψ (a,Q (a,d)) = chartFamily G φ ψ (a,0) + d)
    (y : Pt)
    (hys : y ∈ (if j then chordFlow (P.data stage) 0 1 ⁻¹' edgeStage stage else G.vertexConstraint))
    (hyψ : y ∈ ψ.source) :
    let M := FullPhysicalPreglue.core G (B.construction.physical G φ P)
    let z : ℝ × ℝ := (s,if j then 1 else 0)
    let a := actualParam G B.auxiliaryAxes M B.transport z
    let d := ψ y - ψ (stripMap (M.straightened B.auxiliaryAxes) z)
    a ∈ U → d ∈ ball (0 : Fibre) η → Q (a,d) ∈ B.nativeChart.planes j s := by
  intro M z a d ha hd
  have hz : z ∈ Floer.closedStrip := by cases j <;> simp [z,Floer.closedStrip]
  let S := if j then Q₁ else Q₀
  let ξ (t : ChordInterval) := Q (a,(t.val:ℝ) • d)
  have htd (t : ChordInterval) : (t.val:ℝ) • d ∈ ball (0 : Fibre) η := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) t.property.2).trans_lt (mem_ball_zero_iff.mp hd)
  have hpath (t : ChordInterval) := hQInv a ha _ (htd t)
  have hξ : Continuous ξ := hQ.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_subtype_val.smul continuous_const))
    (fun t ↦ ⟨ha,htd t⟩)
  have hBall (t : ChordInterval) : ξ t ∈ ball 0 B.coefficientSection.tube.radius :=
    mem_ball_zero_iff.mpr ((hpath t).1.trans_le hr)
  have hξ₀ : ξ chordStart = 0 := by
    change Q (a,(0 : ℝ) • d) = 0
    rw [zero_smul,hQ₀ a ha]
  have hZero : ξ chordStart ∈ B.nativeChart.planes j s := by
    rw [hξ₀]; exact Submodule.zero_mem _
  have hCenterDom := (hQInv a ha 0 (mem_ball_self hη)).2.1
  rw [hQ₀ a ha] at hCenterDom
  have hCenter : stripMap (M.straightened B.auxiliaryAxes) z ∈ ψ.source := by
    have H := hCenterDom.2
    change sphereProductNormalize (Dart E) (paramAmbient G φ 0 (actualParam G B.auxiliaryAxes M B.transport z,0)) ∈ ψ.source at H
    rw [paramAmbient_zero_fibre,actualParam_raw,rawAmbient_raw,sphereProductNormalize_inclusion] at H
    exact H
  have hCenterPlane : ψ (stripMap (M.straightened B.auxiliaryAxes) z) ∈ S := by
    cases j
    · apply (h₀.apply_mem_iff hCenter).2
      simpa only [z,Bool.false_eq_true,ite_false,stripMap, show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one chordStart.property] using
        M.straightened_atLower B.auxiliaryAxes (stripParameter s)
    · apply (h₁.apply_mem_iff hCenter).2
      rw [mixedStageCompatibleCore_chordFlow_eq B.auxiliaryAxes hH]
      simpa only [z,ite_true,stripMap, show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one chordFinish.property] using
        M.straightened_atUpper B.auxiliaryAxes (stripParameter s)
  have hyPlane : ψ y ∈ S := by
    cases j
    · exact (h₀.apply_mem_iff hyψ).2 hys
    · exact (h₁.apply_mem_iff hyψ).2 hys
  have hImage (t : ChordInterval) : B.coefficientSection.tube.tube (z,ξ t) ∈
      (mixedStageBoundaryBrane G φ stage j).support := by
    let p := sphereProductNormalize (Dart E) (paramAmbient G φ 0 (a,ξ t))
    have hpSource : p ∈ ψ.source := (hpath t).2.1.2
    have hpChart : ψ p = ψ (stripMap (M.straightened B.auxiliaryAxes) z) + (t.val:ℝ) • d := by
      have H := (hpath t).2.2
      rw [chartFamily_actual_zero] at H
      exact H
    have hpPlane : ψ p ∈ S := by
      rw [hpChart]
      exact S.add_mem hCenterPlane (S.smul_mem _ (S.sub_mem hyPlane hCenterPlane))
    have hUndo := original_tube_undo_eq_parameter G φ M B.transport B.coefficientSection hH hz (ξ t)
    change chordFlow (P.data stage) z.2 0 (B.coefficientSection.tube.tube (z,ξ t)) = p at hUndo
    cases j
    · have hp : p ∈ G.vertexConstraint := (h₀.apply_mem_iff hpSource).1 hpPlane
      change B.coefficientSection.tube.tube (z,ξ t) ∈ (graphBranes G φ Floer.V2.Label.vertex).support
      rw [graphBranes_support]
      have hz0 : z.2 = 0 := rfl
      rw [hz0,chordFlow_self] at hUndo
      exact hUndo ▸ hp
    · have hp : p ∈ chordFlow (P.data stage) 0 1 ⁻¹' edgeStage stage :=
        (h₁.apply_mem_iff hpSource).1 hpPlane
      change B.coefficientSection.tube.tube (z,ξ t) ∈ (nativeStageBrane stage).support
      rw [nativeStageBrane_support]
      change chordFlow (P.data stage) 0 1 p ∈ edgeStage stage at hp
      have hz1 : z.2 = 1 := rfl
      rw [← hUndo,hz1,chordFlow_trans (P.data stage)
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate,chordFlow_self] at hp
      exact hp
  have H := restored_trace_mem_of_fibre_path B j s ξ hξ hBall hImage hZero
  simpa only [ξ,chordFinish,one_smul] using H

end JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_middle_inverse_mem_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_middle_inverse_mem_trace
