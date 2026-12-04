module

public import JainFirst.Floer.GraphDiscSectionRegularity
import all JainFirst.Floer.GraphDiscSectionRegularity
import all JainFirst.Floer.GraphDiscSection

/-!
# A retained constant-disc section and its original support chart

The zero chart uses the exact residual, completed source and physical
map of the regular section. Restricting its neighbourhood keeps the
represented core, finite-radius tube and derivative unchanged.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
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

/-- Shrink one retained regular section while preserving its exact map,
frame, nonlinear residual, derivative and finite-radius tube. -/
def GraphDiscRegularSection.restrictOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    {k : ℤ} (d : GraphDiscRegularSection (p := p) P J centre support k)
    (V : Set (RealCompactDiscW1p (p := p) P)) (hV : IsOpen V) (h0 : 0 ∈ V)
    (hVU : V ⊆ d.U) : GraphDiscRegularSection (p := p) P J centre support k := by
  refine {
    U := V, core := V ∩ d.core, map := d.map, frame := d.frame, residual := d.residual,
    open_U := hV, zero_core := ⟨h0, d.zero_core⟩, core_subset := inter_subset_left,
    core_dense := fun _ h ↦ hV.inter_closure ⟨h, d.core_dense (hVU h)⟩,
    map_zero := d.map_zero, tube := ?_,
    boundary := fun x hx ↦ d.boundary x (hVU hx),
    core_smooth := fun x hx ↦ d.core_smooth x hx.2,
    residual_smooth := d.residual_smooth.mono hVU,
    residual_zero := d.residual_zero,
    residual_physical := fun x hx ↦ d.residual_physical x hx.2,
    linearization := d.linearization, hasFDerivAt_zero := d.hasFDerivAt_zero,
    fredholm := d.fredholm, surjective := d.surjective, index_eq := d.index_eq }
  obtain ⟨R, T, r, hr, hR, hCore, hT, hMap, hInj⟩ := d.tube
  refine ⟨R, T, r, hr, hR, fun x hx ↦ hCore x hx.2, hT.mono ?_,
    fun x hx ↦ hMap x (hVU hx), fun x hx ↦ hInj x (hVU hx)⟩
  rintro z ⟨⟨x, hx, hp⟩, hz, hv⟩
  exact ⟨⟨x, hVU hx, hp⟩, hz, hv⟩

/-- One actual constant-disc regular section with a nonlinear zero chart
to the original support. Every zero maps to that same physical constant. -/
structure GraphConstantDiscMarkedSection (P : Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) (y : M) (support : Set M) (k : ℤ)
    extends GraphDiscRegularSection (p := p) (fun _ ↦ P) J (fun _ ↦ y) support k where
  kernelEvaluation : linearization.ker ≃L[ℝ] P
  kernelEvaluation_raw : ∀ x : linearization.ker,
    (x.val.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm openDisc]
      surfaceJet compactDiscNorm closedDisc (fun _ ↦ (kernelEvaluation x).val)
  zeroChart : OpenPartialHomeomorph
    {x : RealCompactDiscW1p (p := p) (fun _ ↦ P) // residual x = 0} support
  zeroChart_source : zeroChart.source = {x | x.val ∈ U}
  zeroChart_at_zero : (zeroChart ⟨0, residual_zero⟩).val = y
  zeroChart_physical : ∀ x ∈ zeroChart.source, ∀ z ∈ closedDisc,
    map x.val z = (zeroChart x).val

end JainFirst.NativeInterface.V2
