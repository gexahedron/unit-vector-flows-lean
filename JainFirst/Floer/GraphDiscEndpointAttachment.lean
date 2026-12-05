module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.RoundDiscEndpointChart
public import JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalGeometryRestriction
import all JainFirst.Floer.GraphDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance

/-!
# The full original endpoint from one retained physical marked section

The neighbourhood is restricted once to the open region on which the
retained intrinsic evaluation has its physical lift.  Every map, frame,
residual, linearization, source orbit, slice, and quotient remains that
of the same supplied section.  The conclusion is the full original
`DiscEndpointChart`, including the derivative on its actual marked slice.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

local instance graphDiscEndpointAttachmentSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : ℂ → Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {B : DiscClass L} {u : MarkedDisc (L := L) J 1 B}

/-- Assemble every original analytic endpoint clause from the same
retained section, its actual physical frame, and the actual intrinsic
evaluation on its original normalization kernel. -/
theorem graphDiscEndpointChart_of_retainedSection
    (brane : BraneData I M)
    (d : GraphDiscNativeMarkedSection (p := p) P J u
      ((Module.finrank ℝ brane.modelSpace : ℤ) + 2))
    (hg : GraphDiscEndpointGeometry brane d.toGraphDiscSection)
    (e : GraphDiscNativeEvaluation (X := d.normalization.slice.ker)
      brane.model brane.embedding (Subtype.val ⁻¹' d.U)
      (fun x z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL))
    (p₀ : L) (hp : u.map.val.toFun 1 = p₀.val) :
    DiscEndpointChart brane J u p₀ p := by
  obtain ⟨V, hV, h0, hVU, hlift⟩ := e.exists_ambientRestriction
    d.normalization.slice.ker d.open_U (d.core_subset d.zero_core)
  let D := d.restrictOpen V hV h0 hVU
  have hD := hg.restrictNativeMarkedOpen V hV h0 hVU
  refine ⟨P, D.U, D.core, D.map, D.frame, D.residual,
    D.normalization.slice, D.normalization.orbit₀, D.normalization.orbit₁,
    D.open_U, D.zero_core, D.core_subset, D.core_dense, D.map_zero,
    D.residual_smooth, D.residual_zero, D.tube, ?_,
    hD.boundary_tangent, hD.state_variation, hD.frame_bounds, ?_, ?_,
    D.normalization.slice₀, D.normalization.slice₁, ?_, ?_⟩
  · exact fun x hx ↦ ⟨D.core_smooth x hx, D.residual_physical x hx⟩
  · simpa only [graphDiscNormalizationOrbit, graphDiscMarkedSource,
      ite_eq_left rfl] using D.toGraphDiscPhysicalSlicedSection.orbit_raw_physical 0
  · simpa only [graphDiscNormalizationOrbit, graphDiscMarkedSource,
      show (1 : Fin 2) ≠ 0 from by decide, ite_false] using
      D.toGraphDiscPhysicalSlicedSection.orbit_raw_physical 1
  · refine ⟨D.zeroChart, D.zeroChart_source, ?_, ?_⟩
    · have hmem : (⟨0, D.residual_zero⟩ :
          {x : D.normalization.slice.ker // D.residual x.val = 0}) ∈ D.zeroChart.source := by
        rw [D.zeroChart_source]
        exact D.core_subset D.zero_core
      have h := D.zeroChart.map_source hmem
      rwa [D.zeroChart_at_zero] at h
    · intro x hx hf
      apply D.zeroChart_physical ⟨x, hf⟩
      rwa [D.zeroChart_source]
  · refine ⟨e.centre, e.evaluation, ?_, hlift, ?_⟩
    · exact e.centre_map.trans ((congrFun d.map_zero 1).trans hp)
    · obtain ⟨hF, hindex, honto⟩ :=
        D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.sliced_regular
      have hindex' : ContinuousLinearMap.index (𝕜 := ℝ)
          (E := D.normalization.slice.ker)
          (F := Lp E p (surfaceMeasure compactDiscNorm Floer.openDisc))
          (D.linearization.comp D.normalization.slice.ker.subtypeL) =
            (Module.finrank ℝ brane.modelSpace : ℤ) := by
        simpa only [add_sub_cancel_right] using hindex
      exact roundDiscEndpointOperatorAssembly
        D.residual D.linearization D.normalization.slice.ker e.evaluation
        D.normalization.orbit₀ D.normalization.orbit₁
        (Module.finrank ℝ brane.modelSpace) D.hasFDerivAt_zero
        (by simpa only [e.hasFDerivAt_zero.fderiv] using e.hasFDerivAt_zero)
        D.normalization.kernel₀ D.normalization.kernel₁ D.fredholm D.index_eq
        hF hindex' honto e.kernel_fderiv_onto

end JainFirst.NativeInterface.V2
