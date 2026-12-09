module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleTraceBCF
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
public import JainFirst.Pairwise.TrineSpatialCompatiblePrincipal
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles

/-! The actual selected W has native local-S source gauges near each fixed
positive scale. Trace planes, raw jet completion, and Hilbert reference come
from its original face; no later scale, transport, or chart is selected. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient Native.StripAnalysis
open TrineAmbient.GluingProjectionGauge NativeInterface.V2 OrdinaryStage SelectedWeight JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "αp" => Ioi (0 : ℝ)
local notation "V₀" => TrineArcFibre
local notation "H₀" => EuclideanSpace ℂ (Fin 3)
attribute [local instance] complexEuclideanRealInnerProduct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
  (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ)

/-- Both literal native boundary planes of the same measured local-S row. -/
def positiveScaleTrineSourcePlanes (a : αp) : Bool → ℝ → Submodule ℝ V₀ :=
  (W.trineMeasured x side b node a.val a.property).native.chart.planes

/-- The source gauges come from actual C∞ orthogonal projector profiles of the
fixed native Hilbert readout at the reference scale, with both profiles and
their true longitudinal derivatives norm-continuous before gauge assembly. -/
theorem exists_actual_positiveScaleTrineSourceGauge
    (hεL : 0 < εL) (hπ : εL < Real.pi) (ε₀ : αp) :
    ∃ G : ContinuousWeightedSourceGaugeFamily (W.positiveScaleTrineSourcePlanes x side b node) ε₀,
      ∀ (a : G.neighborhood) (z : ℝ × ℝ), 1/4 ≤ |z.1-node| →
        (G.gauge a).forward.toFun z = 1 := by
  let R := W.trineFrames x side b
  let f₀ := TrineFace.preglue b node ε₀.property
  let T₀ := R.transport node ε₀.val ε₀.property
  let e : V₀ ≃L[ℝ] H₀ := trineSpatialReferenceCoordinates f₀ T₀ (F.data aL)
  obtain ⟨p, dp, hP, hD, hPr, hDr⟩ :=
    exists_jointPositiveScaleTrineTraceBCF R node ε₀ e hεL hπ
  let π (a : αp) (j : Bool) (s : ℝ) :=
    jointPositiveScaleTrineTraceProjection R node ε₀.val ε₀.property e j (a.val,s)
  have hSlice (a : αp) (j : Bool) : ContDiff ℝ ∞ (π a j) := by
    let i (s : ℝ) : ℝ × ℝ := (a.val,s)
    have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo i univ positiveScaleEdge := fun s _ ↦ ⟨a.property,mem_univ s⟩
    exact contDiffOn_univ.mp ((contDiffOn_jointPositiveScaleTrineTraceProjection
      R node ε₀.val ε₀.property e hεL hπ j).comp hi.contDiffOn hMap)
  have hFun (a : αp) (j : Bool) : (p a j : ℝ → _) = π a j := funext (hPr a j)
  have hgSmooth (a : αp) (j : Bool) : ContDiff ℝ ∞ (p a j) := by
    rw [hFun a j]
    exact hSlice a j
  have hgD (a : αp) (j : Bool) (s : ℝ) : dp a j s = deriv (p a j) s := by
    rw [hDr, hFun a j]
    exact jointPositiveScaleTrineTraceProjectionDs_eq_deriv
      R node ε₀.val ε₀.property e hεL hπ a.val a.property j s
  have hgI (a : αp) (j : Bool) (s : ℝ) : p a j s * p a j s = p a j s := by
    rw [hPr]
    exact jointPositiveScaleTrineTraceProjection_idempotent
      R node ε₀.val ε₀.property e a.val j s
  let P' := W.positiveScaleTrineSourcePlanes x side b node
  have hgP (a : αp) (j : Bool) (s : ℝ) (v : V₀) :
      p a j s v = v ↔ v ∈ P' a j s := by
    have hQ := (W.trine x side b node a.val a.property).property.1
    rw [hPr]
    change π a j s v = v ↔ v ∈ (W.trine x side b node a.val a.property).val.chart.planes j s
    rw [hQ]
    exact jointPositiveScaleTrineTraceProjection_fixed_iff
      R node ε₀.val ε₀.property e hεL hπ a.val a.property j s v
  let G' := projectionContinuousWeightedSourceGaugeFamily P' p dp hP hD hgSmooth hgD hgI hgP ε₀
  refine ⟨G', ?_⟩
  intro a z hz
  have hOut (j : Bool) : p a.val j z.1 = p ε₀ j z.1 := by
    rw [hPr a.val j z.1, hPr ε₀ j z.1]
    have h := (jointPositiveScaleTrineAxisFrame_eq_exterior R node ε₀.val ε₀.property e j
      a.val.val a.val.property z.1 hz).trans
      (jointPositiveScaleTrineAxisFrame_eq_exterior R node ε₀.val ε₀.property e j
        ε₀.val ε₀.property z.1 hz).symm
    exact congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] H₀ ↦
      trineSpatialGluingTraceProjectionConjugate e (A.range.starProjection)) h
  change (projectionGaugeFamily P' p dp hgSmooth hgD hgI hgP ε₀ a).forward.toFun z = 1
  rw [projectionGaugeFamily_forward]
  simp only [edgeGauge, projectionCorrectionProfile_apply, projectionCorrection,
    hOut false, hOut true, sub_self, zero_mul, smul_zero, add_zero]

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_positiveScaleTrineSourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_positiveScaleTrineSourceGauge
