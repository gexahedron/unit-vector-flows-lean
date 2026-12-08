module

public import JainFirst.Unconditional.DiscScaleFrames.SourceTransport
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Native.SliceStationaryStrips
import all Mathlib.Basic.Real.Basic

/-!
# Continuous physical values of the same transported completed sources

The exact native source gauge determines the actual tube's continuous value
reader on both closed edges, by the already proved weak-jet readback.  Thus
its physical values vary in operator norm even though the retained tubes
were originally supplied one scale at a time.  The compactified values have
the corresponding uniform continuity, including the two full end paths.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace
open Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M}
  {δ ε₀ ε node : ℝ} {side : Bool}

section TwoScales

variable {centre₀ centre : C(Square, M)}
  (Q₀ : ConformalRetainedDiscSection A x lower upper centre₀ δ side node ε₀)
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

/-- The measured source identification acts on the exact native value
reader by the actual pointwise gauge on the whole closed strip. -/
theorem sourceTransport_readValue
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (hδ : 0 ≤ δ)
    (v : FaceConformalW1p side node ε₀ δ Q₀.native.chart.planes) :
    EqOn (Q.readValue (sourceTransport Q₀ Q g hδ v))
      (fun z ↦ g.forward.toFun z (Q₀.readValue v z)) closedStrip := by
  intro z hz
  change Q.native.tube.fullBoundedValue
      (Q.sourceEquiv.symm (sourceTransport Q₀ Q g hδ v)) z = _
  rw [sourceTransport_native]
  exact native_fullBoundedValue_sourceGauge Q₀.native.tube Q.native.tube g hδ
    (Q₀.sourceEquiv.symm v) hz

/-- The readback is pointwise on the actual closed-strip value domain,
so it controls the original `C₀` value norm as well as almost-everywhere jets. -/
theorem sourceTransport_physicalValue
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (hδ : 0 ≤ δ)
    (v : FaceConformalW1p side node ε₀ δ Q₀.native.chart.planes)
    (z : ClosedStripDomain) :
    Q.physicalValue (sourceTransport Q₀ Q g hδ v) z =
      g.forward.toFun z.val (Q₀.physicalValue v z) := by
  have h := sourceTransport_readValue Q₀ Q g hδ v z.property
  change Q.readValue (sourceTransport Q₀ Q g hδ v) z.val =
    g.forward.toFun z.val (Q₀.readValue v z.val) at h
  rw [Q.readValue_eq, Q₀.readValue_eq] at h
  have hz : closedStripValuePoint z.val = z :=
    Subtype.ext (closedStripValuePoint_coe z.property)
  simpa only [hz] using h

omit [CompleteSpace E] in
/-- Both boundary traces, and their converse constraints, are preserved
by exactly the same physical gauge as the completed source transport. -/
theorem sourceTransport_boundary_trace_iff
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (j : Bool) (s : ℝ) (v : E) :
    g.forward.toFun (s, if j then 1 else 0) v ∈ Q.native.chart.planes j s ↔
      v ∈ Q₀.native.chart.planes j s :=
  native_sourceGauge_trace_iff g j s v

end TwoScales

section Family

variable {J : Type} [TopologicalSpace J]
  {scales : J → ℝ} {centres : J → C(Square, M)}
  (Q : ∀ a : J, ConformalRetainedDiscSection A x lower upper (centres a)
    δ side node (scales a))
  (a₀ : J)
  (G : ContinuousWeightedSourceGaugeFamily (fun a ↦ (Q a).native.chart.planes) a₀)

local notation "X₀" => FaceConformalW1p side node (scales a₀) δ (Q a₀).native.chart.planes

/-- A fixed ambient value reader for the chosen family of actual measured
source maps.  It retains the base section's exact physical value reader. -/
def measuredValueReader (a : G.neighborhood) : X₀ →L[ℝ] (Point →ᵇ E) :=
  (BoundedContinuousFunction.applyCLM (G.forwardField a)).comp
    ((Q a₀).native.tube.fullBoundedValue.comp
      (Q a₀).sourceEquiv.symm.toContinuousLinearMap)

omit [CompleteSpace E] in
theorem continuous_measuredValueReader : Continuous (measuredValueReader Q a₀ G) :=
  (BoundedContinuousFunction.applyCLM.continuous.comp G.continuous_forward).clm_comp
    continuous_const

/-- The actual, retained physical value operators after the measured
source identifications, with no second choice of native value representatives. -/
def transportedPhysicalValue (hδ : 0 ≤ δ) (a : G.neighborhood) :
    X₀ →L[ℝ] C₀(ClosedStripDomain, E) :=
  (Q a.val).physicalValue.comp
    (sourceTransport (Q a₀) (Q a.val) (G.gauge a) hδ).toContinuousLinearMap

theorem transportedPhysicalValue_readback (hδ : 0 ≤ δ) (a : G.neighborhood)
    (v : X₀) (z : ClosedStripDomain) :
    transportedPhysicalValue Q a₀ G hδ a v z = measuredValueReader Q a₀ G a v z.val := by
  change (Q a.val).physicalValue
      (sourceTransport (Q a₀) (Q a.val) (G.gauge a) hδ v) z = _
  rw [sourceTransport_physicalValue]
  simp only [measuredValueReader, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.applyCLM_apply, G.forward_apply]
  have hz : closedStripValuePoint z.val = z :=
    Subtype.ext (closedStripValuePoint_coe z.property)
  rw [(Q a₀).native.tube.fullBoundedValue_apply, hz]
  rfl

/-- Restriction to the physical closed-strip domain loses no control:
the ambient reader difference bounds the actual physical operator difference. -/
theorem transportedPhysicalValue_operator_difference (hδ : 0 ≤ δ)
    (a b : G.neighborhood) :
    ‖transportedPhysicalValue Q a₀ G hδ a - transportedPhysicalValue Q a₀ G hδ b‖ ≤
      ‖measuredValueReader Q a₀ G a - measuredValueReader Q a₀ G b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound
    (transportedPhysicalValue Q a₀ G hδ a - transportedPhysicalValue Q a₀ G hδ b)
    (ContinuousLinearMap.opNorm_nonneg
      (measuredValueReader Q a₀ G a - measuredValueReader Q a₀ G b)) ?_
  intro v
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg
      (measuredValueReader Q a₀ G a - measuredValueReader Q a₀ G b)) (norm_nonneg v))).2
  intro z
  change ‖transportedPhysicalValue Q a₀ G hδ a v z -
      transportedPhysicalValue Q a₀ G hδ b v z‖ ≤ _
  rw [transportedPhysicalValue_readback, transportedPhysicalValue_readback]
  exact (((measuredValueReader Q a₀ G a - measuredValueReader Q a₀ G b) v).norm_coe_le_norm
    z.val).trans ((measuredValueReader Q a₀ G a - measuredValueReader Q a₀ G b).le_opNorm v)

/-- The actual physical value realization varies continuously in operator
norm on the fixed base completion, including both genuine boundary traces. -/
theorem continuous_transportedPhysicalValue (hδ : 0 ≤ δ) :
    Continuous (transportedPhysicalValue Q a₀ G hδ) := by
  apply continuous_iff_continuousAt.2
  intro a
  apply (Metric.continuousAt_iff'
    (f := transportedPhysicalValue Q a₀ G hδ) (b := a)).2
  intro r hr
  have h := (Metric.continuousAt_iff'
    (f := measuredValueReader Q a₀ G) (b := a)).1
      (continuous_measuredValueReader Q a₀ G).continuousAt r hr
  filter_upwards [h] with b hb
  apply lt_of_le_of_lt _ hb
  calc
    dist (transportedPhysicalValue Q a₀ G hδ b) (transportedPhysicalValue Q a₀ G hδ a) =
        ‖transportedPhysicalValue Q a₀ G hδ b - transportedPhysicalValue Q a₀ G hδ a‖ :=
      _root_.dist_eq_norm_sub
        (transportedPhysicalValue Q a₀ G hδ b) (transportedPhysicalValue Q a₀ G hδ a)
    _ ≤ ‖measuredValueReader Q a₀ G b - measuredValueReader Q a₀ G a‖ :=
      transportedPhysicalValue_operator_difference Q a₀ G hδ b a
    _ = dist (measuredValueReader Q a₀ G b) (measuredValueReader Q a₀ G a) :=
      (_root_.dist_eq_norm_sub
        (measuredValueReader Q a₀ G b) (measuredValueReader Q a₀ G a)).symm

theorem continuous_transportedPhysicalValue_apply (hδ : 0 ≤ δ) :
    Continuous (fun p : G.neighborhood × X₀ ↦
      (Q p.1.val).physicalValue
        (sourceTransport (Q a₀) (Q p.1.val) (G.gauge p.1) hδ p.2)) :=
  ((continuous_transportedPhysicalValue Q a₀ G hδ).comp continuous_fst).clm_apply continuous_snd

end Family

section CompactValues

variable {P₀ P₁ : Bool → ℝ → Submodule ℝ E}

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- Two genuine tube compactifications are uniformly controlled by the
difference of their literal closed-strip values, even when their traces differ. -/
theorem dist_actual_compactValues_le_dist_physicalValues
    (T₀ : SpatialStripTube I (M := M) δ P₀)
    (T₁ : SpatialStripTube I (M := M) δ P₁)
    {u : StripW1p δ P₀ 4} {v : StripW1p δ P₁ 4}
    (hu : u ∈ T₀.region) (hv : v ∈ T₁.region) :
    dist (T₀.compactValues u) (T₁.compactValues v) ≤ dist (T₀.value u) (T₁.value v) := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  let K : Set Square := {z | dist (T₀.compactValues u z) (T₁.compactValues v z) ≤
    dist (T₀.value u) (T₁.value v)}
  have hK : IsClosed K :=
    isClosed_le ((T₀.compactValues u).continuous.dist (T₁.compactValues v).continuous)
      continuous_const
  have hRange : range e ⊆ K := by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    change dist (T₀.compactValues u (stripParameter s,t))
      (T₁.compactValues v (stripParameter s,t)) ≤ _
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have h₀ := T₀.compactValues_pullback u hu (s,(t : ℝ))
    have h₁ := T₁.compactValues_pullback v hv (s,(t : ℝ))
    rw [ht] at h₀ h₁
    rw [h₀,h₁]
    simpa only [ZeroAtInftyContinuousMap.toBCF_apply,
      ZeroAtInftyContinuousMap.dist_toBCF_eq_dist] using
      BoundedContinuousFunction.dist_coe_le_dist
        (f := (T₀.value u).toBCF) (g := (T₁.value v).toBCF)
        (closedStripValuePoint (s,(t : ℝ)))
  exact (ContinuousMap.dist_le dist_nonneg).2
    (fun z ↦ closure_minimal hRange hK (he z))

end CompactValues

section FamilyCompactValues

variable {J : Type} [TopologicalSpace J]
  {scales : J → ℝ} {centres : J → C(Square, M)}
  (Q : ∀ a : J, ConformalRetainedDiscSection A x lower upper (centres a)
    δ side node (scales a))
  (a₀ : J)
  (G : ContinuousWeightedSourceGaugeFamily (fun a ↦ (Q a).native.chart.planes) a₀)

local notation "X₀" => FaceConformalW1p side node (scales a₀) δ (Q a₀).native.chart.planes

/-- The actual compactified coordinate realization is continuous in the
uniform topology for any continuous fixed-source family in the original regions. -/
theorem continuous_transportedCompactValues
    (hδ : 0 ≤ δ) {K : Type} [TopologicalSpace K]
    (parameter : K → G.neighborhood) (hParameter : Continuous parameter)
    (v : K → X₀) (hv : Continuous v)
    (hRegion : ∀ k, sourceTransport (Q a₀) (Q (parameter k).val)
      (G.gauge (parameter k)) hδ (v k) ∈ (Q (parameter k).val).region) :
    Continuous (fun k ↦ (Q (parameter k).val).native.tube.compactValues
      ((Q (parameter k).val).sourceEquiv.symm
        (sourceTransport (Q a₀) (Q (parameter k).val) (G.gauge (parameter k)) hδ (v k)))) := by
  let f (k : K) := transportedPhysicalValue Q a₀ G hδ (parameter k) (v k)
  have hf : Continuous f :=
    ((continuous_transportedPhysicalValue Q a₀ G hδ).comp hParameter).clm_apply hv
  have hNative (k : K) :
      (Q (parameter k).val).sourceEquiv.symm
        (sourceTransport (Q a₀) (Q (parameter k).val) (G.gauge (parameter k)) hδ (v k)) ∈
        (Q (parameter k).val).native.tube.region := by
    rw [(Q (parameter k).val).native.region_eq]
    exact hRegion k
  apply continuous_iff_continuousAt.2
  intro k
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun j ↦ dist_actual_compactValues_le_dist_physicalValues
      (Q (parameter j).val).native.tube (Q (parameter k).val).native.tube
      (hNative j) (hNative k))
    (tendsto_iff_dist_tendsto_zero.1 hf.continuousAt)

/-- Attaching the actual joint compact tube gives continuity of the
literal native map in the original compact-open topology.  The hypothesis
is about this retained tube, not a separately selected replacement chart. -/
theorem continuous_transportedMap_of_joint_compactTube
    (hδ : 0 ≤ δ)
    (hTube : Continuous (fun p : G.neighborhood × (Square × E) ↦
      (Q p.1.val).native.tube.compactTube p.2))
    {K : Type} [TopologicalSpace K]
    (parameter : K → G.neighborhood) (hParameter : Continuous parameter)
    (v : K → X₀) (hv : Continuous v)
    (hRegion : ∀ k, sourceTransport (Q a₀) (Q (parameter k).val)
      (G.gauge (parameter k)) hδ (v k) ∈ (Q (parameter k).val).region) :
    Continuous (fun k ↦ (Q (parameter k).val).map
      (sourceTransport (Q a₀) (Q (parameter k).val) (G.gauge (parameter k)) hδ (v k))) := by
  have hValues := continuous_transportedCompactValues Q a₀ G hδ
    parameter hParameter v hv hRegion
  have hEval : Continuous (fun p : K × Square ↦
      (Q (parameter p.1).val).native.tube.compactValues
        ((Q (parameter p.1).val).sourceEquiv.symm
          (sourceTransport (Q a₀) (Q (parameter p.1).val)
            (G.gauge (parameter p.1)) hδ (v p.1))) p.2) :=
    continuous_eval.comp ((hValues.comp continuous_fst).prodMk continuous_snd)
  have hPhysical := hTube.comp
    ((hParameter.comp continuous_fst).prodMk (continuous_snd.prodMk hEval))
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine hPhysical.congr fun p ↦ ?_
  change (Q (parameter p.1).val).native.tube.map
      ((Q (parameter p.1).val).sourceEquiv.symm
        (sourceTransport (Q a₀) (Q (parameter p.1).val)
          (G.gauge (parameter p.1)) hδ (v p.1))) p.2 = _
  rw [(Q (parameter p.1).val).native.map_eq]
  rfl

end FamilyCompactValues

end JainFirst.Unconditional.DiscScaleFrames
