module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuous readers on the SAME fixed source of a retained splice gauge.
The bounded value surrogate is identified with every actual tube reader almost
everywhere on the original full strip; no neck continuity of chosen tubes is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => ((volume.restrict Floer.openStrip : Measure Point))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V H M A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] [TopologicalSpace A]
  {P : A → Bool → ℝ → Submodule ℝ V} {a₀ : A}
  (G : ContinuousWeightedSourceGaugeFamily P a₀) {δ : ℝ}

local notation "X" => (StripW1p δ (P a₀) 4)
local notation "Jet" => (V × V × V)

/-- The literal fixed ambient readout of the original source identification. -/
def rawReader (a : G.neighborhood) : X →L[ℝ] Lp Jet 4 μ :=
  (G.forwardAmbient 4 a).comp (StripW1p δ (P a₀) 4).subtypeL

omit [CompleteSpace V] in
theorem continuous_rawReader : Continuous (rawReader G (δ := δ)) := by
  have hc := (G.continuous_ambient 4).1.clm_comp
    (continuous_const (y := (StripW1p δ (P a₀) 4).subtypeL))
  exact hc.congr (fun _ ↦ rfl)

/-- No abstract substitute for the moving source: its raw jets agree exactly. -/
theorem rawReader_eq (hδ : 0 ≤ δ) (a : G.neighborhood) :
    rawReader G (δ := δ) a =
      (StripW1p δ (P a.val) 4).subtypeL.comp
        ((G.gauge a).sourceEquiv δ hδ 4).toContinuousLinearMap :=
  by simpa only [rawReader] using (G.sourceEquiv_forwardAmbient a δ hδ 4).symm

variable (T₀ : SpatialStripTube I (M := M) δ (P a₀))

/-- One fixed tube value reader and the SAME fibre gauge give a bounded
continuous surrogate for the values of every moving original tube. -/
def valueReader (T₀ : SpatialStripTube I (M := M) δ (P a₀)) (a : G.neighborhood) : X →L[ℝ] (Point →ᵇ V) :=
  (BoundedContinuousFunction.applyCLM (G.forwardField a)).comp T₀.fullBoundedValue

omit [CompleteSpace V] in
theorem continuous_valueReader : Continuous (valueReader G T₀) :=
  (BoundedContinuousFunction.applyCLM.continuous.comp G.continuous_forward).clm_comp
    continuous_const

/-- The full original weighted jet has the SAME unweighted physical value.
This equality is on the entire original strip measure, with no neck cutoff. -/
theorem valueReader_ae (hδ : 0 ≤ δ) (a : G.neighborhood)
    (T : SpatialStripTube I (M := M) δ (P a.val)) (x : X) :
    (T.fullBoundedValue ((G.gauge a).sourceEquiv δ hδ 4 x) : Point → V) =ᵐ[μ]
      (valueReader G T₀ a x : Point → V) := by
  filter_upwards [T.fullBoundedValue_ae ((G.gauge a).sourceEquiv δ hδ 4 x),
    T₀.fullBoundedValue_ae x, (G.gauge a).sourceEquiv_jet_ae δ hδ 4 x]
    with z hT h₀ hJet
  rw [hT, hJet]
  simp only [valueReader, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.applyCLM_apply] 
  rw [G.forward_apply a z, h₀, map_smul]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.continuous_rawReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.continuous_rawReader

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.rawReader_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.rawReader_eq

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.continuous_valueReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.continuous_valueReader

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.valueReader_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout.valueReader_ae
