module

public import JainFirst.Unconditional.MovingEndInverse.Native
import all JainFirst.Native.StripAnalysis.FibrePartition

/-! Pulling both trace multipliers back from the midpoint preserves their operator bounds. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
local notation "Y" => StripLp (E := V) p
local notation "W[" δ "," P "]" => StripW1p δ P p
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {P Q P' Q' : Bool → ℝ → Submodule ℝ V}

theorem shift_fibre_jet (A : Point → Endo) (c : ℝ) (z : Point) :
    stripFibreJetField (fun w ↦ A (w+(c,0))) z = stripFibreJetField A (z+(c,0)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [stripFibreJetField_apply,stripFibreJetField_apply,fderiv_comp_add_right]

theorem recenter_fibre_bounds (c : ℝ) (A : StripFibreMap (shiftedStripPlanes P c)
    (shiftedStripPlanes Q c)) (B : StripFibreMap P Q)
    (hB : (fun z : Point ↦ B.toFun (z+(c,0))) = A.toFun) :
    ‖B.sourceMap 0 p‖ ≤ ‖A.sourceMap 0 p‖ ∧ ‖B.targetMap p‖ ≤ ‖A.targetMap p‖ := by
  have hj (z : Point) : stripFibreJetField B.toFun (z+(c,0)) = stripFibreJetField A.toFun z := by
    rw [← shift_fibre_jet,hB]
  have hp := (measurePreserving_nativeStripShift c).quasiMeasurePreserving
  constructor
  · refine (B.sourceMap 0 p).opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg _) ?_
    intro x
    let u := translateStripSource P c p x
    have hu : translateStripSource Q c p (B.sourceMap 0 p x) = A.sourceMap 0 p u := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [translateStripSource_ae Q c p (B.sourceMap 0 p x),
        hp.ae_eq_comp (stripFibreFieldTransport_ae B.toFun B.smooth B.jetBound 0 P Q B.mapsPlanes p x),
        translateStripSource_ae P c p x,
        stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound 0 _ _ A.mapsPlanes p u]
        with z hq hb hx ha
      change ((B.sourceMap 0 p x).val (z+(c,0))) = stripFibreJetField B.toFun (z+(c,0))
        (x.val (z+(c,0))) at hb
      change (A.sourceMap 0 p u).val z = stripFibreJetField A.toFun z (u.val z) at ha
      change u.val z = _ at hx
      rw [hq,hb,hj,ha,hx]
    rw [← norm_translateStripSource_apply Q c p,hu]
    exact ((A.sourceMap 0 p).le_opNorm u).trans_eq
      (congrArg (‖A.sourceMap 0 p‖ * ·) (norm_translateStripSource_apply P c p x))
  · refine (B.targetMap p).opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg _) ?_
    intro y
    have hy : nativeStripTranslateLp p c (B.targetMap p y) =
        A.targetMap p (nativeStripTranslateLp p c y) := by
      apply Lp.ext
      filter_upwards [nativeStripTranslateLp_ae p c (B.targetMap p y),
        hp.ae_eq_comp (B.targetMap_ae p y), nativeStripTranslateLp_ae p c y,
        A.targetMap_ae p (nativeStripTranslateLp p c y)] with z hq hb hx ha
      simp only [Function.comp_apply] at hb
      have hb' : B.toFun (z+(c,0)) = A.toFun z := congrFun hB z
      rw [hq,hb,hb',ha,hx]
    rw [← (nativeStripTranslateLp p c).norm_map (B.targetMap p y),hy]
    exact ((A.targetMap p).le_opNorm _).trans_eq
      (congrArg (‖A.targetMap p‖ * ·) ((nativeStripTranslateLp p c).norm_map y))

theorem recenter_fibre (P Q : Planes) (c : ℝ) (A : StripFibreMap P' Q')
    (hP : P' = shiftedStripPlanes P c) (hQ : Q' = shiftedStripPlanes Q c) :
    ∃ B : StripFibreMap P Q, B.toFun = (fun z : Point ↦ A.toFun (z+(-c,0))) ∧
      ‖B.sourceMap 0 p‖ ≤ ‖A.sourceMap 0 p‖ ∧ ‖B.targetMap p‖ ≤ ‖A.targetMap p‖ := by
  subst P' Q'
  have hp := measurePreserving_nativeStripShift (-c)
  let F : Point → Endo := fun z ↦ A.toFun (z+(-c,0))
  have hs : ContDiffOn ℝ ∞ F Floer.closedStrip := by
    exact A.smooth.comp (show ContDiffOn ℝ ∞ (fun z : Point ↦ z+(-c,0))
      Floer.closedStrip by fun_prop) (by intro z hz; simpa [Floer.closedStrip] using hz)
  have hj : MemLp (stripFibreJetField F) ∞ ν := by
    have eq : stripFibreJetField F =
        (stripFibreJetField A.toFun) ∘ (fun z : Point ↦ z+(-c,0)) :=
      funext (shift_fibre_jet A.toFun (-c))
    rw [eq]
    exact A.jetBound.comp_measurePreserving hp
  have ht (s : ℝ) :
      MapsTo (F (s,0)) (P false s) (Q false s) ∧ MapsTo (F (s,1)) (P true s) (Q true s) := by
    simpa [F,Prod.mk_add_mk,shiftedStripPlanes] using A.mapsPlanes (s + -c)
  let B : StripFibreMap P Q := ⟨F,hs,hj,A.valueBound.comp_measurePreserving hp,ht⟩
  refine ⟨B,rfl,recenter_fibre_bounds p c A B ?_⟩
  funext z
  change A.toFun (z + (c,0) + (-c,0)) = _
  rw [add_assoc,show ((c,0):Point) + (-c,0) = 0 by ext <;> simp,add_zero]

end JainFirst.Native.StripAnalysis
