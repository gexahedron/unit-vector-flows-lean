module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Core
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology

/-!
# Continuity of the same states in their original weighted sources

The source coordinates below use the literal weighted source equivalences of
the retained frame family. Regional evaluation is a universal property of the
original tube, independent of the selected correction states. The concrete
continuation equation-continuity producer must establish that property before
the final theorem is applied to its coherent corrections.

The parameter map allows restriction from the original frame ray to exactly
the correction family's existing ray. There is no later neck, smaller source
ball, new frame, new weight, or new choice of correction.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => ChordInterval × ChordInterval

variable {P Q E H M : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Q → Bool → ℝ → Submodule ℝ E}

section Regional

variable (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
  {q₀ : Q} (G : ContinuousWeightedSourceGaugeFamily planes q₀) (hδ : 0 ≤ δ)

/-- The whole original regional source, expressed in the given source gauge.
No closed ball is substituted for the native region. -/
def GaugeRegion : Set (G.neighborhood × StripW1p δ (planes q₀) 4) :=
  {p | (G.gauge p.1).sourceEquiv δ hδ 4 p.2 ∈ (T p.1.val).region}

/-- Evaluation is the literal compactified tube map at the transported state. -/
def regionalReadout (p : GaugeRegion T G hδ) : C(Square, M) :=
  (T p.val.1.val).map ((G.gauge p.val.1).sourceEquiv δ hδ 4 p.val.2)

/-- The universal geometric continuity premise discharged by the original
equation-continuity producer. This predicate does not refer to a correction
state function or to a chosen native recovery. -/
def RegionalReadoutContinuous : Prop := Continuous (regionalReadout T G hδ)

end Regional

section Coordinates

variable (parameter : P → Q) {p₀ : P}
  (G : ContinuousWeightedSourceGaugeFamily planes (parameter p₀)) (hδ : 0 ≤ δ)
  (state : ∀ p : P, StripW1p δ (planes (parameter p)) 4)

/-- The preimage of the retained source-gauge neighbourhood, in the original
parameter space of the correction family. -/
def GaugeDomain : Set P := parameter ⁻¹' G.neighborhood

/-- The exact correction state read back to the original source at the base
parameter. The inverse is the actual weighted source equivalence. -/
def carriedState (p : GaugeDomain parameter G) : StripW1p δ (planes (parameter p₀)) 4 :=
  ((G.gauge ⟨parameter p.val, p.property⟩).sourceEquiv δ hδ 4).symm (state p.val)

/-- The minimal local source-continuity clause of the coherent correction
family: continuity at each base after its own retained source identification. -/
def SourceCoordinatesContinuous
    (gauges : ∀ p, ContinuousWeightedSourceGaugeFamily planes (parameter p)) : Prop :=
  ∀ p, ContinuousAt (carriedState parameter (gauges p) hδ state)
    ⟨p, (gauges p).base_mem⟩

end Coordinates

section Assembly

variable (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
  (parameter : P → Q) (hParameter : Continuous parameter)
  (gauges : ∀ p, ContinuousWeightedSourceGaugeFamily planes (parameter p))
  (hδ : 0 ≤ δ) (state : ∀ p : P, StripW1p δ (planes (parameter p)) 4)

include hParameter in
/-- Exact source continuity and the independently established regional tube
evaluation give continuity of the SAME compactified physical maps on the
entire original parameter space. In the application, `P` is precisely the
closed ray starting at the coherent family's retained threshold. -/
theorem continuous_nativeMap_of_sourceCoordinates
    (hRegional : ∀ p, state p ∈ (T (parameter p)).region)
    (hCoordinates : SourceCoordinatesContinuous parameter hδ state gauges)
    (hReadout : ∀ p, RegionalReadoutContinuous T (gauges p) hδ) :
    Continuous (fun p ↦ (T (parameter p)).map (state p)) := by
  let U (p : P) := GaugeDomain parameter (gauges p)
  let X (p : P) : Type := StripW1p δ (planes (parameter p)) 4
  let region (p : P) : Set (U p × X p) :=
    {z | ((gauges p).gauge ⟨parameter z.1.val, z.1.property⟩).sourceEquiv δ hδ 4 z.2 ∈
      (T (parameter z.1.val)).region}
  let coordinate (p : P) : U p → X p := carriedState parameter (gauges p) hδ state
  have hRegion (p : P) (q : U p) : (q, coordinate p q) ∈ region p := by
    change ((gauges p).gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4
      ((((gauges p).gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4).symm
        (state q.val)) ∈ (T (parameter q.val)).region
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hRegional q.val
  let readout (p : P) (z : region p) : C(Square, M) :=
    regionalReadout T (gauges p) hδ
      ⟨(⟨parameter z.val.1.val, z.val.1.property⟩, z.val.2), z.property⟩
  have hReadout' (p : P) : Continuous (readout p) := by
    have hQ : Continuous (fun z : region p ↦ parameter z.val.1.val) :=
      hParameter.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hGauge : Continuous (fun z : region p ↦
        (⟨parameter z.val.1.val, z.val.1.property⟩ : (gauges p).neighborhood)) :=
      hQ.subtype_mk _
    have hLift : Continuous (fun z : region p ↦
        (⟨(⟨parameter z.val.1.val, z.val.1.property⟩, z.val.2), z.property⟩ :
          GaugeRegion T (gauges p) hδ)) :=
      (hGauge.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact (hReadout p).comp hLift
  apply continuous_of_local_regional_coordinates U
    (fun p ↦ (gauges p).isOpen_neighborhood.preimage hParameter)
    (fun p ↦ (gauges p).base_mem) X region coordinate hCoordinates hRegion readout hReadout'
    (fun p ↦ (T (parameter p)).map (state p))
  intro p q
  simp only [readout, regionalReadout, coordinate, carriedState,
    ContinuousLinearEquiv.apply_symm_apply]

end Assembly

end JainFirst.Unconditional.ContinuationNativeContinuity
