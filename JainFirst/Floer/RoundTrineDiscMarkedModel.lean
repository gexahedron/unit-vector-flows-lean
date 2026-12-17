module

public import JainFirst.Floer.RoundTrineDiscMarkedCentre
import all JainFirst.DiscLinearization

/-! The exact marked weak zero carrier and its literal curved boundary evaluation. -/

public noncomputable section

open Complex Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1300000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

abbrev RoundTrineDiscBoundaryChart (hq : 2 < q) (i : Fin 3) :=
  OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i))

abbrev RoundTrineDiscCentreSlice (hq : 2 < q) (i : Fin 3) := (roundTrineDiscMarkedSlice hq i).ker

/-- The actual weak Cauchy–Riemann zeros in the exact bounded central slice. -/
abbrev RoundTrineDiscMarkedWeakZero (hq : 2 < q) (i : Fin 3) (e : RoundTrineDiscBoundaryChart hq i) :=
  {x : RoundTrineDiscCentreSlice hq i // triangleDiscNonlinearDbar hq i e x.val = 0}

/-- The actual first-boundary value of a full curved Sobolev graph state. -/
def roundTrineWeakBoundaryValue (hq : 2 < q) (i : Fin 3)
    (x : boundaryMapSet hq (triangleChartLagrangian i)) : triangleChartLagrangian i :=
  ⟨representativeL hq x.val (circleInclusion 1), x.property (1 : Circle)⟩

theorem continuous_roundTrineWeakBoundaryValue (hq : 2 < q) (i : Fin 3) :
    Continuous (roundTrineWeakBoundaryValue hq i) := by
  let L : DiscW1p V q →L[ℝ] V := (ContinuousMap.evalCLM ℝ (circleInclusion 1)).comp (representativeL hq)
  exact (L.continuous.comp continuous_subtype_val).subtype_mk _

end JainFirst.PaperFaithful.Pearl2
