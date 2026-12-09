module

public import JainFirst.Unconditional.DiscScaleFrames.LocalChart
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach

/-! Literal operator-norm continuous readers of the retained disc-scale source. -/
@[expose] public noncomputable section
open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology
namespace JainFirst.Unconditional.DiscEquationContinuity
open Floer Floer.V4 NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace DiscScaleFrames
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Pos" => Ioi (0 : ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : Pos → C(Square,M)}
  {δ node : ℝ} {side : Bool}
  {Q : ∀ a : Pos, ConformalRetainedDiscSection A x lower upper (centre a) δ side node a.val}
  {a₀ : Pos} (D : DiscScaleFrameFamily Q a₀)
local notation "X₀" => FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes
local notation "Raw" => StripLp (E := E × E × E) 4
local notation "Y" => StripLp (E := E) 4

def rawReader (a : D.gauge.neighborhood) : X₀ →L[ℝ] Raw :=
  (FaceConformalW1p side node a.val.val δ (Q a.val).native.chart.planes).subtypeL.comp
    (D.source a).toContinuousLinearMap

def dsReader (a : D.gauge.neighborhood) : X₀ →L[ℝ] Y :=
  (((ContinuousLinearMap.fst ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).compLpL 4 ν).comp (rawReader D a)

def dtReader (a : D.gauge.neighborhood) : X₀ →L[ℝ] Y :=
  (((ContinuousLinearMap.snd ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).compLpL 4 ν).comp (rawReader D a)

def d0Reader (a : D.gauge.neighborhood) : X₀ →L[ℝ] Y :=
  ((ContinuousLinearMap.fst ℝ E (E × E)).compLpL 4 ν).comp (rawReader D a)

def valueReader (a : D.gauge.neighborhood) : X₀ →L[ℝ] (Point →ᵇ E) :=
  measuredValueReader Q a₀ D.gauge a

theorem continuous_rawReader : Continuous (rawReader D) :=
  continuous_sourceFamilyMap_reader Q D.gauge D.weight_nonneg

theorem continuous_readers :
    Continuous (dsReader D) ∧ Continuous (dtReader D) ∧ Continuous (d0Reader D) ∧
      Continuous (valueReader D) := by
  have h := continuous_rawReader D
  exact ⟨continuous_const.clm_comp h, continuous_const.clm_comp h,
    continuous_const.clm_comp h, continuous_measuredValueReader Q a₀ D.gauge⟩

theorem readers_ae (a : D.gauge.neighborhood) (v : X₀) :
    ∀ᵐ z ∂ν,
      dsReader D a v z = ((D.source a v).val z).2.1 ∧
      dtReader D a v z = ((D.source a v).val z).2.2 ∧
      d0Reader D a v z = ((D.source a v).val z).1 := by
  have hs := ((ContinuousLinearMap.fst ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL (p := 4) (D.source a v).val
  have ht := ((ContinuousLinearMap.snd ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL (p := 4) (D.source a v).val
  have h0 := (ContinuousLinearMap.fst ℝ E (E × E)).coeFn_compLpL (p := 4) (D.source a v).val
  filter_upwards [hs,ht,h0] with z hzs hzt hz0
  exact ⟨hzs,hzt,hz0⟩

theorem valueReader_eq (a : D.gauge.neighborhood) (v : X₀) {z : Point}
    (hz : z ∈ closedStrip) :
    valueReader D a v z = (Q a.val).readValue (D.source a v) z := by
  have h := sourceTransport_readValue (Q a₀) (Q a.val) (D.gauge.gauge a)
    D.weight_nonneg v hz
  change (Q a.val).readValue (D.source a v) z =
    (D.gauge.gauge a).forward.toFun z ((Q a₀).readValue v z) at h
  simpa only [valueReader, measuredValueReader, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.applyCLM_apply, D.gauge.forward_apply,
    ConformalRetainedDiscSection.readValue, ContinuousLinearEquiv.coe_coe] using h.symm

def flatEquation (a : D.gauge.neighborhood) (v : X₀) : Y :=
  faceConformalLpIsometry side node a.val.property ((Q a.val).equation (D.source a v))

def pulledEquation (a : D.gauge.neighborhood) (v : X₀) :
    Lp E 4 (faceConformalMeasure side node a₀.val) :=
  (D.target a).symm ((Q a.val).equation (D.source a v))

theorem pulledEquation_eq_flat (a : D.gauge.neighborhood) (v : X₀) :
    pulledEquation D a v =
      (faceConformalLpIsometry side node a₀.property).symm (flatEquation D a v) := rfl
end JainFirst.Unconditional.DiscEquationContinuity
