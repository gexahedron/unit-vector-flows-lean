module

public import JainFirst.Floer.GraphDiscSlicedRegularSection
public import JainFirst.Floer.GraphDiscRightSliceNormalization
public import JainFirst.Floer.RoundDiscProductFredholm
public import JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube

/-! Actual two-factor native tube, nonlinear section and its full regular
derivative. The derivative is obtained by the chain rule on the literal
product completion, and its index is the sum of the same factor indices. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- Construct the section on the literal paired native source, using
the actual product manifold frame and the actual product Lp target. -/
theorem exists_graphDiscProductSlicedRegularSection
    (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (a : ℂ → M) (b : ℂ → N) (S : Set M) (T : Set N)
    (k l : ℤ) (d : GraphDiscRegularSection (p := p) P A a S k)
    (e : GraphDiscRegularSection (p := p) Q B b T l)
    (nrm : GraphDiscSliceNormalization (roundDiscProductDerivative d.linearization e.linearization)) :
    Nonempty (GraphDiscSlicedRegularSection (p := p) (fun z ↦ (P z).prod (Q z))
      (discProductStructure A B) (fun z ↦ (a z, b z)) (S ×ˢ T) (k + l)) := by
  obtain ⟨U, core, hU, h0, hC, hD, hUi, hCi, hT⟩ :=
    exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
      d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  let G := roundDiscProductDomainEquiv (p := p) P Q
  have hr := roundDiscProductDerivative_regular d.linearization e.linearization
    d.fredholm e.fredholm d.surjective e.surjective
  refine ⟨{
    U := U, core := core, map := roundDiscProductMap d.map e.map,
    frame := fun x z ↦ roundDiscProductTangentFrame (d.frame (G x).1 z) (e.frame (G x).2 z),
    residual := roundDiscProductResidual d.residual e.residual,
    open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := ?_, tube := hT, boundary := ?_, core_smooth := ?_,
    residual_smooth := (roundDiscProductResidual_contDiffOn d.residual_smooth e.residual_smooth).mono hUi,
    residual_zero := ?_, residual_physical := ?_,
    linearization := roundDiscProductDerivative d.linearization e.linearization,
    hasFDerivAt_zero := ?_, fredholm := hr.1, surjective := hr.2.2, index_eq := ?_,
    normalization := nrm
  }⟩
  · funext z
    change (d.map (G 0).1 z, e.map (G 0).2 z) = (a z, b z)
    rw [G.map_zero]
    exact Prod.ext (congrFun d.map_zero z) (congrFun e.map_zero z)
  · intro x hx w
    exact ⟨d.boundary (G x).1 (hUi hx).1 w, e.boundary (G x).2 (hUi hx).2 w⟩
  · intro x hx
    exact (d.core_smooth (G x).1 (hCi hx).1).prodMk (e.core_smooth (G x).2 (hCi hx).2)
  · apply (roundDiscProductResidual_eq_zero d.residual e.residual 0).2
    rw [G.map_zero]
    exact ⟨d.residual_zero, e.residual_zero⟩
  · intro x hx
    have ho : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    filter_upwards [roundDiscProductResidual_ae d.residual e.residual x,
      d.residual_physical (G x).1 (hCi hx).1,
      e.residual_physical (G x).2 (hCi hx).2, ho] with z hres hd he hz
    rw [hres, hd, he]
    exact (roundDiscProductPhysicalResidual_apply A B (d.map (G x).1) (e.map (G x).2) z hz
      (d.frame (G x).1 z) (e.frame (G x).2 z)
      (d.core_smooth (G x).1 (hCi hx).1) (e.core_smooth (G x).2 (hCi hx).2)).symm

  · apply roundDiscProductResidual_hasFDerivAt
    · simpa only [map_zero, Prod.fst_zero] using d.hasFDerivAt_zero
    · simpa only [map_zero, Prod.snd_zero] using e.hasFDerivAt_zero
  · rw [hr.2.1, d.index_eq, e.index_eq]

end JainFirst.NativeInterface.V2
