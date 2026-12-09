module

public import JainFirst.Floer.V4.Cards.PinnedFredholm
import all JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Polygon

/-!
# Consequences of the actual pinned nonlinear chart

The centre of a realizing chart is a zero of its nonlinear section, because its observed
residual is the equation of the actual configuration and observation is injective.
The compactness of the bulk closure follows already from its containment in the disc;
avoiding the punctures is the separate, nontrivial coverage condition in `RealizesPinned`.

These facts do not construct a chart, identify its derivative with an excision operator,
or prove the two-sided geometric norm comparisons.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : FloerGeometry (form := form) L}
  {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- A nonlinear presentation of an actual configuration vanishes at its centre.
Injectivity of the observed target is essential to this conclusion. -/
theorem OperatorChart.Realizes.nonlinear_zero
    {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : OperatorChart D X B F} {u : D.Configurations X x z}
    (h : OperatorChart.Realizes D A u) : A.nonlinear 0 = 0 := by
  obtain ⟨U, -, h0, hs0, -, -, hdomain, hmap, -, -, -, hobserve, -, -, hres, -⟩ := h
  apply hobserve
  ext w
  rw [LinearMap.map_zero]
  have hvalue := (hres 0 h0 hs0).2 w
  rw [hvalue]
  have hzero : polygonResidual D (X := X) (A.domain 0) (A.map 0) w.val = 0 := by
    rw [hdomain, hmap]
    exact sub_eq_zero.2 (u.val.2.solution.equation w.val w.property)
  simp only [hzero, map_zero, Pi.zero_apply]

/-- The strict derivative in any realizing Banach chart is the identical derivative
used by all pinned Fredholm, grading and regularity cards. -/
theorem OperatorChart.Realizes.hasStrictFDerivAt
    {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : OperatorChart D X B F} {u : D.Configurations X x z}
    (h : OperatorChart.Realizes D A u) :
    HasStrictFDerivAt A.nonlinear (fderiv ℝ A.nonlinear 0) 0 := by
  obtain ⟨U, hU, h0, -, -, hC1, -⟩ := h
  exact (hC1.contDiffAt (hU.mem_nhds h0)).hasStrictFDerivAt_fderiv (by norm_num)

/-- The bulk closure is compact before any end estimate is supplied. Its inclusion
in the punctured surface, required by `RealizesPinned`, is an additional condition. -/
theorem pinnedBulkRegion_isCompact_closure (A : PinnedOperatorChart D X) :
    IsCompact (closure (pinnedBulkRegion D A)) := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro w hw
  exact Metric.ball_subset_closedBall hw.1

end JainFirst.Floer.V4
