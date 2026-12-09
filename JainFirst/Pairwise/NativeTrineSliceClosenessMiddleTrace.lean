module

public import JainFirst.Pairwise.NativeTrineSliceClosenessMiddleInverse
public import JainFirst.Pairwise.NativeTrineSliceClosenessReversePlane
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-! Reverse reading of the actual two middle trine boundary conditions,
using the same retained fibre, fixed Darboux plane and original phase
normalization. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 200000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" j => (ite (j = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius ℓ
local notation "Φ" => compactChordSplice
  (trineGluingChordReadout L.representative.map D ψ)
  (trineGluingChordReadout R.representative.map D ψ) I.left_alignment I.right_alignment
local notation "feature" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap L.representative.map L.transport)
  (trineSpatialResidualFeatureMap R.representative.map R.transport)
local notation "planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B
local notation "frame" => chordSplicedFibreJacobian D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment

/-- A physical brane value in the small original middle fibre reads
back into its exact moving source plane. -/
theorem trine_retained_middle_reverse_trace {ℓ s r : ℝ}
    (Z : Packet ℓ) (j : Bool) (hs : |s| ≤ ℓ/2) (hr : 0 < r) (hrI : r ≤ I.radius)
    (hFlat : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow D 0 (time j) ⁻¹' stripLabels globalTrine globalEquators j) (B j))
    (hD : ∀ y ∈ ball (0:Fibre) r,
      ‖(ContinuousLinearMap.inverse (fiberDerivative Φ (feature ℓ (s,time j),0))).comp
        (fiberDerivative Φ (feature ℓ (s,time j),y)) - 1‖ ≤ (1/2 : ℝ))
    {x : Fibre} (hx : x ∈ ball 0 (r/2))
    (hTrace : Z.tube.tube ((s,time j),x) ∈ stripLabels globalTrine globalEquators j) :
    x ∈ planes ℓ j s := by
  let z : Point := (s,time j)
  let q := feature ℓ z
  have hz : z ∈ Floer.closedStrip := by cases j <;> norm_num [z,Floer.closedStrip]
  have hz' : |z.1| ≤ ℓ/2 := hs
  have hFrame := Z.frame_literal z hz hz'
  let Dq := fiberDerivative Φ (q,0)
  let J := ContinuousLinearMap.inverse Dq
  let H (y : Fibre) := J (Φ (q,y) - Φ (q,0))
  let C := (B j).comap Dq.toLinearMap
  have hPlane : planes ℓ j s = C := by
    rw [Z.middle_planes j s hs]
    change (B j).comap (frame ℓ z).toLinearMap = C
    rw [hFrame.1]
  have hBall (y : Fibre) (hy : y ∈ ball 0 r) : y ∈ ball 0 I.radius :=
    ball_subset_ball hrI hy
  have hCentre := Z.middle z hz hz' 0 (mem_ball_self I.radius_pos)
  have hq : q ∈ I.neighbourhood := hCentre.1
  obtain ⟨A,hA⟩ := hFrame.2
  have hA' : Dq = (A : Fibre →L[ℝ] Fibre) := hFrame.1.symm.trans hA.symm
  have hJ : J = (A.symm : Fibre →L[ℝ] Fibre) := by
    change ContinuousLinearMap.inverse Dq = _
    rw [hA',ContinuousLinearMap.inverse_equiv]
  have hToC (y : Fibre) (hy : y ∈ B j) : J y ∈ C := by
    change Dq (J y) ∈ B j
    simpa [hA',hJ] using hy
  have hDer (y : Fibre) (hy : y ∈ ball 0 r) :
      HasFDerivAt H (J.comp (fiberDerivative Φ (q,y))) y := by
    have hDom : (q,y) ∈ I.neighbourhood ×ˢ ball 0 I.radius := ⟨hq,hBall y hy⟩
    have hφ := hasFDerivAt_fiberDerivative Φ (p := (q,y))
      ((I.splice_smooth.contDiffAt ((I.neighbourhood_open.prod isOpen_ball).mem_nhds hDom)).differentiableAt (by simp))
    exact J.hasFDerivAt.comp y (hφ.sub_const (Φ (q,0)))
  have hTarget (y : Fibre) (hy : y ∈ ball 0 r)
      (hm : Z.tube.tube (z,y) ∈ stripLabels globalTrine globalEquators j) :
      Φ (q,y) ∈ B j := by
    obtain ⟨_,hCoord,hChart,hTube,_⟩ := Z.middle z hz hz' y (hBall y hy)
    rw [← hCoord] at hChart hTube
    have hct := I.chart_target (ball_subset_closedBall hChart)
    apply (hFlat.symm_apply_mem_iff hct).1
    change chordFlow D 0 (time j) (ψ.symm (Φ (q,y))) ∈ stripLabels globalTrine globalEquators j
    rw [← show chordFlowChartTube D ψ (z.2,Φ (q,y)) =
      chordFlow D 0 (time j) (ψ.symm (Φ (q,y))) from rfl, ← hTube]
    exact hm
  have hZeroTarget : Φ (q,0) ∈ B j := hTarget 0 (mem_ball_self hr)
    (Z.traces j s 0 (mem_ball_self I.radius_pos) (Submodule.zero_mem _))
  rw [hPlane]
  apply mem_plane_of_near_identity_fibre C H hr
    (fun y hy ↦ (hDer y hy).differentiableAt) ?_ ?_ hx
    (hToC _ ((B j).sub_mem (hTarget x (ball_subset_ball (half_le_self hr.le) hx) hTrace) hZeroTarget))
  · intro y hy
    rw [(hDer y hy).fderiv]
    exact hD y hy
  · intro y hy hyC
    apply hToC
    exact (B j).sub_mem
      (hTarget y hy (Z.traces j s y (hBall y hy) (hPlane.symm ▸ hyC))) hZeroTarget

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.trine_retained_middle_reverse_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trine_retained_middle_reverse_trace
