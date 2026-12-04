module

public import JainFirst.Floer.GraphDiscPhysicalOrbit
public import JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.Floer.GraphDiscPhysicalOrbit
import all JainFirst.Floer.GraphConstantDiscMarkedSection

/-!
# One original physical section with its actual marked conformal chart

The full derivative, its retained source normalization, both physical
automorphism directions, and the original marked conformal quotient
chart refer to one nonlinear section on one original completed source.
Shrinking its neighbourhood preserves every physical and linear field.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restrict one physical section without changing its nonlinear map,
residual, full derivative, source slice or either actual source orbit. -/
def GraphDiscPhysicalSlicedSection.restrictOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    {k : ℤ} (d : GraphDiscPhysicalSlicedSection (p := p) P J centre support k)
    (W : Set (RealCompactDiscW1p (p := p) P)) (hW : IsOpen W) (h0 : 0 ∈ W)
    (hWU : W ⊆ d.U) : GraphDiscPhysicalSlicedSection (p := p) P J centre support k where
  toGraphDiscSlicedRegularSection := {
    toGraphDiscRegularSection := d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.restrictOpen
      W hW h0 hWU
    normalization := d.normalization }
  physical_orbit := d.physical_orbit

/-- A constructed physical section whose retained marked slice charts
the original full-class conformal quotient with the same maps and mark. -/
structure GraphDiscNativeMarkedSection (P : ℂ → Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) {support : Set M} {B : DiscClass support}
    (u₀ : MarkedDisc (L := support) J 1 B) (k : ℤ)
    extends GraphDiscPhysicalSlicedSection (p := p) P J u₀.map.val.toFun support k where
  reference_mark : u₀.mark 0 = ⟨1, by simp [discBoundary]⟩
  zeroChart : OpenPartialHomeomorph
    {x : normalization.slice.ker // residual x.val = 0} (DiscModuli J 1 B)
  zeroChart_source : zeroChart.source = {x | x.val.val ∈ U}
  zeroChart_at_zero : zeroChart ⟨0, residual_zero⟩ = Quotient.mk _ u₀
  zeroChart_physical : ∀ x ∈ zeroChart.source,
    ∃ u : MarkedDisc (L := support) J 1 B,
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      EqOn u.map.val.toFun (map x.val.val) closedDisc ∧ zeroChart x = Quotient.mk _ u

end JainFirst.NativeInterface.V2
