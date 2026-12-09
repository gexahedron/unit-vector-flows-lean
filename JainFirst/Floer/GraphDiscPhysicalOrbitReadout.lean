module

public import JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
public import JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiRegularity
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphCliffordDiscSection

/-! Exact data readouts for the selected physical-source section constructors.
These equations keep subsequent evaluation and marked-quotient constructions
on the identical map, residual, derivative and marked source normalization. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

section Pi

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The selected finite-product physical section retains exactly the
supplied factor data under the original source and target assembly. -/
theorem graphDiscPiPhysicalSlicedSection_readout (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P a) ((d a).map 0) ((d a).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (hconstant : ∀ i, i ≠ a → ∃ y : M, centre i = fun _ ↦ y) :
    let D := graphDiscPiPhysicalSlicedSection P A J hJ centre support k d a N hactive hconstant
    D.map = graphDiscPiMap (fun i ↦ (d i).map) ∧
    D.residual = graphDiscPiResidual P (fun i ↦ (d i).residual) ∧
    D.linearization = graphDiscPiDerivative P (fun i ↦ (d i).linearization) ∧
    HEq D.normalization (graphDiscPiNormalization P a (fun i ↦ (d i).linearization) N) :=
  ⟨rfl, rfl, rfl, HEq.rfl⟩

end Pi

section Active

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The explicit active trine constructor uses the same supplied off-shell
chart for its map, nonlinear residual, derivative and source slice. -/
theorem graphActiveTrinePhysicalSlicedSectionOfChart_readout (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) :
    let D := graphActiveTrinePhysicalSlicedSectionOfChart hq i g d
    D.map = d.map ∧ D.residual = roundTrineDiscAmbientResidual hq i d.e ∧
    D.linearization = roundTrineAmbientResidualL i ∧
    HEq D.normalization (graphActiveTrineDiscNormalization hq i) :=
  ⟨rfl, rfl, rfl, HEq.rfl⟩

/-- Either hemisphere retains the identical native map, scalar CR section,
actual derivative and source normalization after its prescribed rotation. -/
theorem graphCliffordActivePhysicalSlicedSection_readout (hq : 2 < q) (k : Bool) (a : Circle) :
    let D := graphCliffordActivePhysicalSlicedSection hq k a
    D.map = graphCliffordFactorMap hq k a true ∧
    D.residual = graphCliffordFactorResidual hq true ∧
    HEq D.linearization (roundTorusMovingHemisphereDiscNativeResidual (q := q)) ∧
    HEq D.normalization (graphActiveHemisphereDiscNormalization hq) :=
  ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

end Active

end JainFirst.NativeInterface.V2
