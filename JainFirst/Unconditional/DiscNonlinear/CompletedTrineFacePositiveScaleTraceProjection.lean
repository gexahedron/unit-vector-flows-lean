module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleAxisFrame
public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets
import all JainFirst.Pairwise.TrineSpatialIndexAxisGram
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart

/-! The original local-S boundary projector and its first longitudinal jet
depend smoothly on the positive scale. The projection uses one fixed
Hilbert readout and the literal same boundary planes. -/

@[expose] public noncomputable section

open Function Matrix Set Filter
open scoped ContDiff Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient Native.StripAnalysis
open JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

local notation "V" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Endo" => V →L[ℝ] V
attribute [local instance] complexEuclideanRealInnerProduct

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) (node : ℝ)
  (ε₀ : ℝ) (hε₀ : 0 < ε₀) (e : V ≃L[ℝ] H)

/-- Exact orthogonal range projection in the fixed Hilbert readout,
conjugated back to the original normed native fibre. -/
def jointPositiveScaleTrineTraceProjection (j : Bool) (p : ℝ × ℝ) : Endo :=
  trineSpatialGluingTraceProjectionConjugate e ((jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j p).range.starProjection)

variable (hεL : 0 < εL) (hπ : εL < Real.pi)

theorem isOpen_positiveScaleEdge : IsOpen positiveScaleEdge := isOpen_Ioi.prod isOpen_univ

include hεL hπ in
theorem contDiffOn_jointPositiveScaleTrineTraceProjection (j : Bool) :
    ContDiffOn ℝ ∞ (jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j) positiveScaleEdge := by
  have hAxis := contDiffOn_jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e hεL hπ j
  apply (isOpen_positiveScaleEdge.contDiffOn_iff).2
  intro p hp
  have hA := hAxis.contDiffAt (isOpen_positiveScaleEdge.mem_nhds hp)
  have hI := (jointPositiveScaleTrineAxisFrame_range_and_injective
    R node ε₀ hε₀ e hεL hπ j p.1 hp.1 p.2).2
  exact (trineSpatialGluingTraceProjectionConjugate e).contDiff.contDiffAt.comp p
    (hA.starProjection_range hI)

include hεL hπ in
theorem jointPositiveScaleTrineTraceProjection_eq_original
    (ε : ℝ) (hε : 0 < ε)
    (hEdge : ∀ (j : Bool) (t : ChordInterval),
      TrineFace.preglue b node hε
        (t, if j = true then chordFinish else chordStart) ∈ (trineArcBrane j).support)
    (j : Bool) (s : ℝ) :
    jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,s) =
      trineSpatialGluingTraceProjectionWithReadout (TrineFace.preglue b node hε)
        (R.transport node ε hε) e hEdge j (stripParameter s) := by
  have hR := (jointPositiveScaleTrineAxisFrame_range_and_injective
    R node ε₀ hε₀ e hεL hπ j ε hε s).1
  apply ContinuousLinearMap.ext
  intro v
  rw [trineSpatialGluingTraceProjectionWithReadout_apply]
  change e.symm ((jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)).range.starProjection (e v)) = _
  exact congrArg (fun U : Submodule ℝ H ↦ e.symm (U.starProjection (e v))) hR

include hεL hπ in
theorem jointPositiveScaleTrineTraceProjection_fixed_iff
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s : ℝ) (v : V) :
    jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,s) v = v ↔
      v ∈ trineSpatialPlanes (TrineFace.preglue b node hε) (R.transport node ε hε)
        (TrineFace.preglue_edges b node hε) j s := by
  let P := trineSpatialPlanes (TrineFace.preglue b node hε) (R.transport node ε hε)
    (TrineFace.preglue_edges b node hε) j s
  have hR := (jointPositiveScaleTrineAxisFrame_range_and_injective
    R node ε₀ hε₀ e hεL hπ j ε hε s).1
  let U := (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)).range
  change e.symm (U.starProjection (e v)) = v ↔ v ∈ P
  constructor
  · intro he
    have hEq : U.starProjection (e v) = e v :=
      (e.apply_symm_apply _).symm.trans (congrArg e he)
    have hv : e v ∈ U := Submodule.starProjection_eq_self_iff.mp hEq
    change e v ∈ (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)).range at hv
    rw [hR] at hv
    obtain ⟨w, hw, hew⟩ := hv
    have hWV : w = v := e.injective hew
    change w ∈ P at hw
    rw [hWV] at hw
    exact hw
  · intro hv
    have hm : e v ∈ U := by
      change e v ∈ (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)).range
      rw [hR]
      exact ⟨v,hv,rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hm, e.symm_apply_apply]

theorem jointPositiveScaleTrineTraceProjection_idempotent
    (ε : ℝ) (j : Bool) (s : ℝ) :
    let p := jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,s)
    p * p = p := by
  let U := (jointPositiveScaleTrineAxisFrame R node ε₀ hε₀ e j (ε,s)).range
  apply ContinuousLinearMap.ext
  intro v
  change e.symm (U.starProjection (e (e.symm (U.starProjection (e v))))) =
    e.symm (U.starProjection (e v))
  rw [e.apply_symm_apply,
    Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem (e v))]

/-- The true derivative obtained by holding scale fixed and differentiating
in the longitudinal direction. -/
def jointPositiveScaleTrineTraceProjectionDs (j : Bool) (p : ℝ × ℝ) : Endo :=
  fderiv ℝ (jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j) p (0,1)

include hεL hπ in
theorem contDiffOn_jointPositiveScaleTrineTraceProjectionDs (j : Bool) :
    ContDiffOn ℝ ∞ (jointPositiveScaleTrineTraceProjectionDs R node ε₀ hε₀ e j) positiveScaleEdge :=
  ((contDiffOn_jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e hεL hπ j).fderiv_of_isOpen
    isOpen_positiveScaleEdge (by simp)).clm_apply contDiffOn_const

include hεL hπ in
theorem jointPositiveScaleTrineTraceProjectionDs_eq_deriv
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s : ℝ) :
    jointPositiveScaleTrineTraceProjectionDs R node ε₀ hε₀ e j (ε,s) =
      deriv (fun t : ℝ ↦ jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,t)) s := by
  have hp : (ε,s) ∈ positiveScaleEdge := ⟨hε, mem_univ s⟩
  have hP := (contDiffOn_jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e hεL hπ j).contDiffAt
    (isOpen_positiveScaleEdge.mem_nhds hp)
  have hi : HasDerivAt (fun t : ℝ ↦ (ε,t)) (0,1) s :=
    (hasDerivAt_const s ε).prodMk (hasDerivAt_id s)
  exact ((hP.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi).deriv.symm

theorem jointPositiveScaleTrineTraceProjection_eq_exterior
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s t : ℝ) (hs : 1/4 ≤ |s-node|) (ht : 1/4 ≤ |t-node|) :
    jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,s) =
      jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,t) := by
  have h := (jointPositiveScaleTrineAxisFrame_eq_exterior R node ε₀ hε₀ e j ε hε s hs).trans
    (jointPositiveScaleTrineAxisFrame_eq_exterior R node ε₀ hε₀ e j ε hε t ht).symm
  exact congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] H ↦
    trineSpatialGluingTraceProjectionConjugate e (A.range.starProjection)) h

include hεL hπ in
theorem jointPositiveScaleTrineTraceProjectionDs_eq_zero_exterior
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s : ℝ) (hs : 1/4 < |s-node|) :
    jointPositiveScaleTrineTraceProjectionDs R node ε₀ hε₀ e j (ε,s) = 0 := by
  rw [jointPositiveScaleTrineTraceProjectionDs_eq_deriv R node ε₀ hε₀ e hεL hπ ε hε j s]
  have hOpen : IsOpen {t : ℝ | 1/4 < |t-node|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have h : (fun t : ℝ ↦ jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,t))
      =ᶠ[𝓝 s] (fun _ ↦ jointPositiveScaleTrineTraceProjection R node ε₀ hε₀ e j (ε,s)) := by
    filter_upwards [hOpen.mem_nhds hs] with t ht
    exact jointPositiveScaleTrineTraceProjection_eq_exterior R node ε₀ hε₀ e
      ε hε j t s (le_of_lt ht) hs.le
  rw [h.deriv_eq, deriv_const]

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineTraceProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineTraceProjection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineTraceProjection_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineTraceProjection_fixed_iff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineTraceProjectionDs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.contDiffOn_jointPositiveScaleTrineTraceProjectionDs

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineTraceProjectionDs_eq_zero_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineTraceProjectionDs_eq_zero_exterior

/-- info: 'JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineTraceProjection_eq_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.jointPositiveScaleTrineTraceProjection_eq_original
