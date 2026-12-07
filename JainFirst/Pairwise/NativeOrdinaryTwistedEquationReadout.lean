module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationOffset
public import JainFirst.Pairwise.NativeTrineRestoredEquationReadout
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes

/-!
The actual original twisted source with its selected bounded gauge gives
norm-continuous maps to the unweighted bounded value field and the three
original weighted L⁴ jet slots. The only value reader frozen at the
base is a reader of the *same* original tube, pulled through its already
selected constant twist; its application agrees a.e. with the actual
moving restored tube after the latter's selected twist.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue JainFirst.Analysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (a : NeckRay W)
  (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Point" => ℝ × ℝ
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => volume.restrict Floer.openStrip
local notation "X" => StripW1p δ (twistedPlanes W a) 4
local notation "Raw" => Lp (Fibre × Fibre × Fibre) 4 ν
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

/-- The projections of the retained native chart are exactly those of
its own coefficient tube. This is solely an explicit type transport
across the opaque chart interface, not a second choice of planes. -/
theorem literalPlanes_eq_coefficientPlanes (R : NeckRay W) :
    literalPlanes W R = mixedStageCompatibleCoreSpatialPlanes G φ (B R).auxiliaryAxes
      (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (B R).transport := by
  simp only [literalPlanes, RestoredPreglue.nativeChart, CoefficientSection.chart]

def stripPlanesCongr {p q : Bool → ℝ → Submodule ℝ Fibre} (h : p = q) :
    StripW1p δ p 4 ≃L[ℝ] StripW1p δ q 4 := by
  subst q
  exact ContinuousLinearEquiv.refl ℝ (StripW1p δ p 4)

theorem stripPlanesCongr_val {p q : Bool → ℝ → Submodule ℝ Fibre} (h : p = q)
    (x : StripW1p δ p 4) :
    (stripPlanesCongr h x).val = x.val := by
  subst q
  rfl

def literalCoefficientState (R : NeckRay W) :
    StripW1p δ (literalPlanes W R) 4 ≃L[ℝ]
      StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ (B R).auxiliaryAxes
        (FullPhysicalPreglue.core G ((B R).construction.physical G φ P)) (B R).transport) 4 :=
  stripPlanesCongr (literalPlanes_eq_coefficientPlanes W R)

theorem literalCoefficientState_val (R : NeckRay W) (x : StripW1p δ (literalPlanes W R) 4) :
    (literalCoefficientState W R x).val = x.val :=
  stripPlanesCongr_val _ _

/-- The retained native chart uses the actual coefficient tube's region
under this projection-only type transport. -/
theorem literalCoefficientState_mem_region (R : NeckRay W)
    (x : StripW1p δ (literalPlanes W R) 4) :
    literalCoefficientState W R x ∈ (B R).coefficientSection.tube.region ↔
      x ∈ (B R).nativeChart.region := by
  simp only [literalCoefficientState, stripPlanesCongr,
    literalPlanes, RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

/-- The transported state evaluates the very same restored section map. -/
theorem literalCoefficientState_equation (R : NeckRay W)
    (x : StripW1p δ (literalPlanes W R) 4) :
    (B R).coefficientSection.equation (B R).offset (literalCoefficientState W R x) =
      (B R).nativeChart.sectionMap x := by
  simp only [literalCoefficientState, stripPlanesCongr,
    literalPlanes, RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

/-- Freeze the same native tube's value reader at the base, as a map
from the actual twisted source there. -/
def twistedBaseValue : X →L[ℝ] (Point →ᵇ Fibre) :=
  (((cornerTwist (T a)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuousBounded Point).comp
    (B a).coefficientSection.tube.fullBoundedValue).comp
    ((literalCoefficientState W a).toContinuousLinearMap.comp (literalSourceTwist W a).toContinuousLinearMap)

theorem twistedBaseValue_ae (x : X) :
    (twistedBaseValue W a x : Point → Fibre) =ᵐ[ν]
      fun z ↦ Real.exp (-δ * |z.1|) • (x.val z).1 := by
  filter_upwards [(B a).coefficientSection.tube.fullBoundedValue_ae
      (literalCoefficientState W a (literalSourceTwist W a x)),
    literalSourceTwist_ae W a x] with z hC hx
  change (cornerTwist (T a)).symm ((B a).coefficientSection.tube.fullBoundedValue
    (literalCoefficientState W a (literalSourceTwist W a x)) z) = _
  rw [hC, literalCoefficientState_val, hx, map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- Apply the exact selected gauge to the reference's twisted raw
value. Its operator norm varies continuously, on the full strip. -/
def gaugedTwistedValue (R : A.neighborhood) : X →L[ℝ] (Point →ᵇ Fibre) :=
  (BoundedContinuousFunction.applyCLM (A.forwardField R)).comp (twistedBaseValue W a)

theorem continuous_gaugedTwistedValue :
    Continuous (gaugedTwistedValue W a A) :=
  (BoundedContinuousFunction.applyCLM.continuous.comp A.continuous_forward).clm_comp continuous_const

theorem gaugedTwistedValue_ae (R : A.neighborhood) (x : X) :
    (gaugedTwistedValue W a A R x : Point → Fibre) =ᵐ[ν]
      fun z ↦ (cornerTwist (T R.val)).symm
        ((B R.val).coefficientSection.tube.fullBoundedValue
          (literalCoefficientState W R.val (intoLiteral W a A R x)) z) := by
  filter_upwards [twistedBaseValue_ae W a x, intoLiteral_jet_ae W a A R x,
    (B R.val).coefficientSection.tube.fullBoundedValue_ae
      (literalCoefficientState W R.val (intoLiteral W a A R x))]
    with z hBase hJet hMoved
  simp only [gaugedTwistedValue, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.applyCLM_apply]
  rw [A.forward_apply R z, hBase, hMoved, literalCoefficientState_val, hJet, map_smul, map_smul,
    LinearIsometryEquiv.symm_apply_apply]

/-- The selected gauge's exact twisted raw jets, arranged in
longitudinal, transverse and value order for the restored equation. -/
def ordinaryWeightedDsProj : Raw →L[ℝ] Y :=
  ((ContinuousLinearMap.fst ℝ Fibre Fibre).comp
    (ContinuousLinearMap.snd ℝ Fibre (Fibre × Fibre))).compLpL 4 ν

def ordinaryWeightedDtProj : Raw →L[ℝ] Y :=
  ((ContinuousLinearMap.snd ℝ Fibre Fibre).comp
    (ContinuousLinearMap.snd ℝ Fibre (Fibre × Fibre))).compLpL 4 ν

def ordinaryWeightedD0Proj : Raw →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre)).compLpL 4 ν

local notation "rr" R:max => NativeTrineRestoredEquation.rawReader A (δ := δ) R

def gaugedTwistedDs (R : A.neighborhood) : X →L[ℝ] Y := ordinaryWeightedDsProj.comp (rr R)
def gaugedTwistedDt (R : A.neighborhood) : X →L[ℝ] Y := ordinaryWeightedDtProj.comp (rr R)
def gaugedTwistedD0 (R : A.neighborhood) : X →L[ℝ] Y := ordinaryWeightedD0Proj.comp (rr R)

theorem gaugedTwistedWeightedReaders_continuous :
    Continuous (gaugedTwistedDs W a A) ∧ Continuous (gaugedTwistedDt W a A) ∧
      Continuous (gaugedTwistedD0 W a A) := by
  have h := NativeTrineRestoredEquation.continuous_rawReader A (δ := δ)
  exact ⟨continuous_const.clm_comp h, continuous_const.clm_comp h, continuous_const.clm_comp h⟩

/-- All three readers are the literal original chart's raw jets after
applying the same inverse twist on each component, not a surrogate norm. -/
theorem gaugedTwistedWeightedReaders_ae (R : A.neighborhood) (x : X) :
    ∀ᵐ z ∂ν,
      let Θ := cornerTwist (T R.val)
      let w := (intoLiteral W a A R x).val z
      gaugedTwistedDs W a A R x z = Θ.symm w.2.1 ∧
      gaugedTwistedDt W a A R x z = Θ.symm w.2.2 ∧
      gaugedTwistedD0 W a A R x z = Θ.symm w.1 := by
  let y := (A.gauge R).sourceEquiv δ hw.1.le 4 x
  have hy : (rr R) x = y.val := by
    rw [NativeTrineRestoredEquation.rawReader_eq A hw.1.le R]
    rfl
  have hs := ((ContinuousLinearMap.fst ℝ Fibre Fibre).comp
    (ContinuousLinearMap.snd ℝ Fibre (Fibre × Fibre))).coeFn_compLpL (p := 4) y.val
  have ht := ((ContinuousLinearMap.snd ℝ Fibre Fibre).comp
    (ContinuousLinearMap.snd ℝ Fibre (Fibre × Fibre))).coeFn_compLpL (p := 4) y.val
  have h0 := (ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre)).coeFn_compLpL (p := 4) y.val
  filter_upwards [literalSourceTwist_ae W R.val y, hs, ht, h0] with z hTw hS hT h0z
  change ordinaryWeightedDsProj ((rr R) x) z =
    (cornerTwist (T R.val)).symm ((literalSourceTwist W R.val y).val z).2.1 ∧
    ordinaryWeightedDtProj ((rr R) x) z =
    (cornerTwist (T R.val)).symm ((literalSourceTwist W R.val y).val z).2.2 ∧
    ordinaryWeightedD0Proj ((rr R) x) z =
    (cornerTwist (T R.val)).symm ((literalSourceTwist W R.val y).val z).1
  rw [hy, hTw]
  simpa only [LinearIsometryEquiv.symm_apply_apply, ordinaryWeightedDsProj, ordinaryWeightedDtProj,
    ordinaryWeightedD0Proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] using And.intro hS (And.intro hT h0z)

variable (φ)

/-- The single actual parameter map for the ordinary equation. The
offset occupies its own slot and is never replaced by zero. -/
def ordinaryRestoredParameter (R : A.neighborhood) : RestoredBanachParameter X Jet Fibre :=
  (fixedReferenceBackground φ W a R.val, gaugedTwistedValue W a A R,
    (gaugedTwistedDs W a A R, gaugedTwistedDt W a A R, gaugedTwistedD0 W a A R),
    (literalTargetTwist W R.val).symm (B R.val).offset)

theorem continuousOn_ordinaryRestoredParameter (hW : NeckContinuousFrames W)
    {N : Set A.neighborhood}
    (hoff : ContinuousOn (fun R : A.neighborhood ↦ (literalTargetTwist W R.val).symm (B R.val).offset) N) :
    ContinuousOn (ordinaryRestoredParameter φ W a A) N :=
  ((continuous_fixedReferenceBackground φ W hW a).comp continuous_subtype_val).continuousOn.prodMk
    ((continuous_gaugedTwistedValue W a A).continuousOn.prodMk
      (((gaugedTwistedWeightedReaders_continuous W a A).1.continuousOn.prodMk
        ((gaugedTwistedWeightedReaders_continuous W a A).2.1.continuousOn.prodMk
          (gaugedTwistedWeightedReaders_continuous W a A).2.2.continuousOn)).prodMk hoff))

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.gaugedTwistedWeightedReaders_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.gaugedTwistedWeightedReaders_ae
