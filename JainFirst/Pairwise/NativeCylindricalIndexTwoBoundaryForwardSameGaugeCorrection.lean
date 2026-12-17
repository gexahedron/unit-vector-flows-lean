module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardGaugeBounds
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardOriginalSlice
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardRootContinuity

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the **already selected** fixed-weight corrected state
at an arbitrary long reference length. Its actual original inverse,
quadratic residual, and phase kernel are restricted to one common
local source gauge. No new nonlinear root is selected. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance sameGaugeCorrectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace α] {a₀ : α} {P : α → Bool → ℝ → Submodule ℝ E} {δ : ℝ}

local notation "Source" p:max => (StripW1p δ (P p) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "Phase" => (ℝ × ℝ)

/-- This conclusion concerns the same chosen native weighted state
family. The exact operator/phase continuity and the literal jointly
continuous nonlinear remainder are the inputs proved by finite
coefficient readout in the moving original tube. -/
theorem continuousAt_cylindrical_same_selectedCorrection_in_sourceGauge
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (f : ∀ p : G.neighborhood, Source p.val → Target)
    (D : ∀ p : G.neighborhood, Source p.val →L[ℝ] Target)
    (Λ : ∀ p : G.neighborhood, Source p.val →L[ℝ] Phase)
    (Sq : ∀ p : G.neighborhood, Target →L[ℝ] Source p.val)
    (x : ∀ p : G.neighborhood, Source p.val)
    {M C R r : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hr : 0 < r)
    (hR : 2*r ≤ R) (hSmall : 4*(2*M)*(4*C)*r ≤ 1)
    (hSq : ∀ p, (D p).comp (Sq p) = ContinuousLinearMap.id ℝ Target)
    (hRange : ∀ p, (Sq p).range = (Λ p).ker) (hBound : ∀ p, ‖Sq p‖ ≤ M)
    (hX : ∀ p, Λ p (x p) = 0 ∧ f p (x p) = 0 ∧ ‖x p‖ ≤ r/4)
    (hQuad : ∀ p : G.neighborhood, ∀ u : Source p.val, u ∈ closedBall (0 : Source p.val) R →
      ∀ v : Source p.val, v ∈ closedBall (0 : Source p.val) R →
      ‖remainder (f p) (D p) u-remainder (f p) (D p) v‖ ≤ C*(‖u‖+‖v‖)*‖u-v‖)
    (hPhase : Surjective (Λ ⟨a₀,G.base_mem⟩))
    (hAug : Continuous (fun p ↦ ((D p).prod (Λ p)).comp
      ((G.gauge p).sourceEquiv δ hδ 4).toContinuousLinearMap))
    (W₀ : Set G.neighborhood) (hW₀ : IsOpen W₀) (ha₀ : (⟨a₀,G.base_mem⟩ : G.neighborhood) ∈ W₀)
    (hF : ContinuousOn (fun p : G.neighborhood × Source a₀ ↦
      f p.1 ((G.gauge p.1).sourceEquiv δ hδ 4 p.2)) (W₀ ×ˢ ball (0 : Source a₀) r)) :
    ContinuousAt (fun p ↦ ((G.gauge p).sourceEquiv δ hδ 4).symm (x p))
      (⟨a₀,G.base_mem⟩ : G.neighborhood) := by
  let : CompleteSpace (Source a₀) := Submodule.topologicalClosure.completeSpace _
  let a : G.neighborhood := ⟨a₀,G.base_mem⟩
  let s (p : G.neighborhood) := (G.gauge p).sourceEquiv δ hδ 4
  let ff (p : G.neighborhood) (u : Source a₀) := f p (s p u)
  let d (p : G.neighborhood) := (D p).comp (s p).toContinuousLinearMap
  let phase (p : G.neighborhood) := (Λ p).comp (s p).toContinuousLinearMap
  let q (p : G.neighborhood) := (s p).symm.toContinuousLinearMap.comp (Sq p)
  let xx (p : G.neighborhood) := (s p).symm (x p)
  have hP : Surjective (phase a) := hPhase.comp (s a).surjective
  have hAug' : Continuous (fun p ↦ (d p).prod (phase p)) := hAug
  have hD (p : G.neighborhood) : (d p).comp (q p) = ContinuousLinearMap.id ℝ Target ∧
      (q p).range = (phase p).ker :=
    cylindrical_transport_originalPhaseInverse (s p) (D p) (Λ p) (Sq p) (hSq p) (hRange p)
  obtain ⟨V,hV,haV,hQ⟩ := exists_cylindrical_originalPhaseInverse_continuous d phase q a hAug'
    (fun p ↦ (hD p).1) (fun p ↦ (hD p).2) hP
  have hNorm := eventually_cylindrical_sourceGauge_norms G hδ
  obtain ⟨U,hUN,hU,haU⟩ := mem_nhds_iff.mp hNorm
  let W := V ∩ (U ∩ W₀)
  have hW : IsOpen W := hV.inter (hU.inter hW₀)
  have haW : a ∈ W := ⟨haV,haU,ha₀⟩
  let aW : W := ⟨a,haW⟩
  let fW (p : W) := ff p.val
  let dW (p : W) := d p.val
  let qW (p : W) := q p.val
  let xW (p : W) := xx p.val
  have hQW (v : Target) : Continuous (fun p : W ↦ qW p v) :=
    (hQ v).comp (continuous_subtype_val.subtype_mk (fun p : W ↦ p.property.1))
  have hFd : Continuous (fun p : G.neighborhood ↦ d p) := by
    let fst : (Target × Phase) →L[ℝ] Target := ContinuousLinearMap.fst ℝ Target Phase
    exact (continuous_const (y := fst)).clm_comp hAug'
  have hDc : ContinuousAt (fun p ↦ dW p (xW aW)) aW :=
    ((hFd.comp continuous_subtype_val).clm_apply continuous_const).continuousAt
  have hFW : ContinuousOn (fun p : W × Source a₀ ↦ fW p.1 p.2)
      (univ ×ˢ ball (0 : Source a₀) r) :=
    hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨p.1.property.2.2,hp.2⟩)
  have hAll (p : W) :
      ‖qW p‖ ≤ 2*M ∧
      (∀ u : Source a₀, u ∈ closedBall (0 : Source a₀) r →
        ∀ v : Source a₀, v ∈ closedBall (0 : Source a₀) r →
        ‖remainder (fW p) (dW p) u-remainder (fW p) (dW p) v‖ ≤ (4*C)*(‖u‖+‖v‖)*‖u-v‖) ∧
      xW p ∈ (qW p).range ∧ fW p (xW p) = 0 ∧ ‖xW p‖ ≤ r/2 := by
    have hG := hUN p.property.2.1
    have hx : x p.val ∈ (Sq p.val).range := by rw [hRange]; exact (hX p.val).1
    exact (cylindrical_transport_selected_correction_bounds (s p.val) hG.1 hG.2.1
      (f p.val) (D p.val) (Sq p.val) hM hC hR (hSq p.val) (hBound p.val)
      (hQuad p.val) (x p.val) hx (hX p.val).2.1 (hX p.val).2.2).2
  have hState : ContinuousAt xW aW :=
    continuousAt_cylindrical_selectedPhaseZero fW dW qW xW aW
      (by positivity) (by positivity) (fun p ↦ (hD p.val).1) (fun p ↦ (hAll p).1) hQW hDc
      (fun p ↦ (hAll p).2.2.1) (fun p ↦ (hAll p).2.2.2.1)
      (Eventually.of_forall fun p ↦ mem_closedBall_zero_iff.mpr ((hAll p).2.2.2.2.trans (by linarith)))
      (mem_ball_zero_iff.mpr ((hAll aW).2.2.2.2.trans_lt (by linarith)))
      (fun p ↦ (hAll p).2.1) hSmall hFW
  have hState' : ContinuousWithinAt xx W a :=
    (continuousWithinAt_iff_continuousAt_domRestrict xx haW).2 hState
  exact hState'.continuousAt (hW.mem_nhds haW)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.continuousAt_cylindrical_same_selectedCorrection_in_sourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.continuousAt_cylindrical_same_selectedCorrection_in_sourceGauge
