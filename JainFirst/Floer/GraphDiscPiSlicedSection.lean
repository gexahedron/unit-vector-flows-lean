module

public import JainFirst.Floer.GraphDiscSlicedRegularSection
public import JainFirst.Floer.GraphDiscPiSlicedRegularity
public import JainFirst.Floer.GraphDiscPiRegularity
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphDiscPiRegularity

/-!
# The same finite-product section with its actual active source slice

All fields use one retained product tube and one genuine nonlinear CR
section. The full derivative, its surjectivity and its index are obtained
from the actual factor derivatives on the original raw-jet completion.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- Construct the full original finite-product section and its regular
derivative simultaneously, without choosing an unrelated residual. -/
theorem exists_graphDiscPiSlicedRegularSection (P : ι → ℂ → Submodule ℝ E)
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) y) i,
      J y v i = A i (y i) (v i))
    (centre : ι → ℂ → M) (support : ι → Set M) (k : ι → ℤ)
    (d : ∀ i, GraphDiscRegularSection (p := p) (P i) (A i) (centre i) (support i) (k i))
    (a : ι) (N : GraphDiscSliceNormalization (d a).linearization) :
    Nonempty (GraphDiscSlicedRegularSection (p := p) (graphDiscPiPlanes P) J
      (fun z i ↦ centre i z) (Set.pi Set.univ support) (∑ i, k i)) := by
  obtain ⟨U, core, hU, h0, hC, hD, hUi, hCi, hT⟩ :=
    exists_graphDiscPi_tubularRealization (P := P)
      (fun i ↦ (d i).open_U) (fun i ↦ (d i).zero_core)
      (fun i ↦ (d i).core_subset) (fun i ↦ (d i).core_dense) (fun i ↦ (d i).tube)
  let G := graphDiscPiDomainEquiv (p := p) P
  let m := graphDiscPiMap (fun i ↦ (d i).map)
  have hr := graphDiscPiDerivative_regular P (fun i ↦ (d i).linearization)
    (fun i ↦ (d i).fredholm) (fun i ↦ (d i).surjective)
  refine ⟨{
    U := U, core := core, map := m,
    frame := fun x ↦ graphDiscPiFrame (m x) (fun i ↦ (d i).frame (G x i)),
    residual := graphDiscPiResidual P (fun i ↦ (d i).residual),
    open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := ?_, tube := hT, boundary := ?_, core_smooth := ?_,
    residual_smooth := graphDiscPiResidual_contDiffOn P (fun i ↦ (d i).residual_smooth) hUi,
    residual_zero := graphDiscPiResidual_zero P _ (fun i ↦ (d i).residual_zero),
    residual_physical := ?_,
    linearization := graphDiscPiDerivative P (fun i ↦ (d i).linearization),
    hasFDerivAt_zero := ?_, fredholm := hr.1, surjective := hr.2.2, index_eq := ?_,
    normalization := graphDiscPiNormalization P a (fun i ↦ (d i).linearization) N
  }⟩
  · funext z i
    change (d i).map (G 0 i) z = centre i z
    rw [G.map_zero]
    exact congrFun (d i).map_zero z
  · intro x hx w i _
    exact (d i).boundary (G x i) (hUi x hx i) w
  · intro x hx
    exact contMDiffOn_pi_iff.2 fun i ↦ (d i).core_smooth (G x i) (hCi x hx i)
  · intro x hx
    exact graphDiscPiResidual_ae_physical P A J hJ (fun i ↦ (d i).map)
      (fun i ↦ (d i).frame) (fun i ↦ (d i).residual) x
      (fun i ↦ (d i).core_smooth (G x i) (hCi x hx i))
      (fun i ↦ (d i).residual_physical (G x i) (hCi x hx i))
  · apply graphDiscPiResidual_hasFDerivAt
    intro i
    simpa only [map_zero, Pi.zero_apply] using (d i).hasFDerivAt_zero
  · exact hr.2.1.trans (Finset.sum_congr rfl fun i _ ↦ (d i).index_eq)

end JainFirst.NativeInterface.V2
