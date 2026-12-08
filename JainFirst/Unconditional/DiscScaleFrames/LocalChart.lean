module

public import JainFirst.Unconditional.DiscScaleFrames.SourceFamily
public import JainFirst.Unconditional.DiscScaleFrames.TargetTransport
public import JainFirst.Unconditional.DiscScaleFrames.PhysicalValues
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredPhysicalBall
import all Mathlib.Basic.Real.Basic

/-!
# A retained positive-scale frame family and an actual common source ball

The packet retains one native gauge and the literal jointly continuous
compact tube. All later source, target and physical realizations are derived
from these same witnesses. A local bound also supplies one fixed source ball
inside every original chart region on a neighbourhood of the base scale.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace
open Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Pos" => Ioi (0 : ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : Pos → C(Square,M)}
  {δ node : ℝ} {side : Bool}
  (Q : ∀ a : Pos, ConformalRetainedDiscSection A x lower upper (centre a) δ side node a.val)
  (a₀ : Pos)

/-- A frame family for the original measured rows. The compact tube and
radius fields refer to these rows, not to an independently selected chart. -/
structure DiscScaleFrameFamily where
  gauge : ContinuousWeightedSourceGaugeFamily (fun a ↦ (Q a).native.chart.planes) a₀
  weight_nonneg : 0 ≤ δ
  radius : ℝ
  radius_pos : 0 < radius
  radius_eq : ∀ a, (Q a).native.tube.radius = radius
  compactTube_continuous : Continuous (fun p : Pos × (Square × E) ↦
    (Q p.1).native.tube.compactTube p.2)

namespace DiscScaleFrameFamily

variable {Q a₀} (D : DiscScaleFrameFamily Q a₀)

local notation "X₀" => FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes

/-- The source identification retained for every subsequent equation. -/
def source (a : D.gauge.neighborhood) : X₀ ≃L[ℝ]
    FaceConformalW1p side node a.val.val δ (Q a.val).native.chart.planes :=
  sourceFamilyMap Q D.gauge D.weight_nonneg a

/-- The target identification retained with the same base scale. -/
def target (a : D.gauge.neighborhood) :
    Lp E 4 (faceConformalMeasure side node a₀.val) ≃ₗᵢ[ℝ]
      Lp E 4 (faceConformalMeasure side node a.val.val) :=
  targetTransport side node a₀.property a.val.property

theorem source_base : D.source ⟨a₀,D.gauge.base_mem⟩ = ContinuousLinearEquiv.refl ℝ X₀ :=
  sourceFamilyMap_base Q D.gauge D.weight_nonneg

omit [CompleteSpace E] in
theorem target_base : D.target ⟨a₀,D.gauge.base_mem⟩ =
    LinearIsometryEquiv.refl ℝ (Lp E 4 (faceConformalMeasure side node a₀.val)) :=
  targetTransport_base side node a₀.property

omit [CompleteSpace E] in
theorem target_operator_bounds (a : D.gauge.neighborhood) :
    ‖(D.target a).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(D.target a).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
  targetTransport_operator_bounds side node a₀.property a.val.property

/-- The same source family acts continuously on the actual physical values. -/
theorem physicalValue_continuous : Continuous (fun a : D.gauge.neighborhood ↦
    (Q a.val).physicalValue.comp (D.source a).toContinuousLinearMap) :=
  continuous_transportedPhysicalValue Q a₀ D.gauge D.weight_nonneg

omit [CompleteSpace E] in
/-- Both genuine boundary trace constraints and their converses are
preserved by the gauge underlying the retained completed source map. -/
theorem boundary_trace_iff (a : D.gauge.neighborhood) (j : Bool) (s : ℝ) (v : E) :
    (D.gauge.gauge a).forward.toFun (s,if j then 1 else 0) v ∈
        (Q a.val).native.chart.planes j s ↔ v ∈ (Q a₀).native.chart.planes j s :=
  sourceTransport_boundary_trace_iff (Q a₀) (Q a.val) (D.gauge.gauge a) j s v

/-- A common closed ball of the fixed completed source lies in the same
original regions locally in scale. The chosen source maps and their
inverses are bounded on that very neighbourhood. -/
theorem exists_local_window :
    ∃ B > (0:ℝ), ∃ ρ > (0:ℝ), ∃ U : Set D.gauge.neighborhood,
      IsOpen U ∧ (⟨a₀,D.gauge.base_mem⟩ : D.gauge.neighborhood) ∈ U ∧
      ∀ a ∈ U,
        ‖(D.source a).toContinuousLinearMap‖ ≤ B ∧
        ‖(D.source a).symm.toContinuousLinearMap‖ ≤ B ∧
        ∀ v ∈ closedBall (0 : X₀) ρ, D.source a v ∈ (Q a.val).region := by
  obtain ⟨B,hB,U,hU,hBase,hBounds⟩ :=
    exists_sourceFamilyMap_local_bound Q D.gauge D.weight_nonneg
  let base : D.gauge.neighborhood := ⟨a₀,D.gauge.base_mem⟩
  let L (a : D.gauge.neighborhood) :=
    (Q a.val).physicalValue.comp (D.source a).toContinuousLinearMap
  let C := ‖L base‖+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (ContinuousLinearMap.opNorm_nonneg (L base)) zero_lt_one
  let U' := U ∩ {a : D.gauge.neighborhood | ‖L a‖ < C}
  have hL : Continuous L := D.physicalValue_continuous
  have hNorm : Continuous (fun a : D.gauge.neighborhood ↦ ‖L a‖) :=
    Continuous.norm (f := L) hL
  have hU' : IsOpen U' := hU.inter (isOpen_lt hNorm continuous_const)
  have hBase' : base ∈ U' := by
    refine ⟨hBase,?_⟩
    change ‖L base‖ < ‖L base‖ + 1
    exact lt_add_one (‖L base‖)
  let ρ := (D.radius/2)/(C+1)
  have hρ : 0 < ρ := div_pos (half_pos D.radius_pos) (by linarith)
  refine ⟨B,hB,ρ,hρ,U',hU',hBase',?_⟩
  intro a ha
  obtain ⟨hF,hI⟩ := hBounds a ha.1
  refine ⟨hF,hI,fun v hv ↦ ?_⟩
  have hvn : ‖v‖ ≤ ρ := mem_closedBall_zero_iff.mp hv
  have hValue : ‖L a v‖ ≤ D.radius/2 := calc
    _ ≤ C*‖v‖ := (L a).le_of_opNorm_le ha.2.le v
    _ ≤ C*ρ := mul_le_mul_of_nonneg_left hvn hC.le
    _ ≤ (C+1)*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    _ = D.radius/2 := by
      dsimp only [ρ]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (show C+1 ≠ 0 by linarith)]
  apply ((Q a.val).mem_region_iff_physicalValue_norm_lt (D.source a v)).2
  rw [D.radius_eq]
  exact hValue.trans_lt (half_lt_self D.radius_pos)

/-- Continuity of the literal compactified native maps on any continuous
family of states in the retained original regions. In particular this
applies to the fixed ball of `exists_local_window`. -/
theorem map_continuous {K : Type} [TopologicalSpace K]
    (parameter : K → D.gauge.neighborhood) (hParameter : Continuous parameter)
    (v : K → X₀) (hv : Continuous v)
    (hRegion : ∀ k, D.source (parameter k) (v k) ∈ (Q (parameter k).val).region) :
    Continuous (fun k ↦ (Q (parameter k).val).map (D.source (parameter k) (v k))) := by
  have hTube : Continuous (fun p : D.gauge.neighborhood × (Square × E) ↦
      (Q p.1.val).native.tube.compactTube p.2) :=
    D.compactTube_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact continuous_transportedMap_of_joint_compactTube Q a₀ D.gauge D.weight_nonneg
    hTube parameter hParameter v hv hRegion

end DiscScaleFrameFamily

end JainFirst.Unconditional.DiscScaleFrames
