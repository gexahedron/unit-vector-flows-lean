module

public import JainFirst.Floer.GraphDiscPhysicalGeometry
public import JainFirst.Floer.GraphDiscNativeMarkedSection
public import JainFirst.Floer.GraphDiscMarkedChartRestriction
public import JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscPhysicalGeometry
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscMarkedChartRestriction
import all JainFirst.Floer.GraphDiscNativeEvaluation

/-!
# One open restriction of the physical section and its marked chart

The original marked quotient chart can be restricted along with its
physical section without changing any representative, operator, slice
or frame.  An open evaluation neighbourhood in the retained slice also
comes from a suitable open neighbourhood in the full completed source.
Thus local evaluation and the physical endpoint clauses can eventually
be imposed on one common neighbourhood of the same section.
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

local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Restrict the marked quotient chart and physical section together.
The nonlinear map, frame, residual, derivative, slice and source-orbit
vectors remain literally those of the supplied section. -/
def GraphDiscNativeMarkedSection.restrictOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {support : Set M} {B : DiscClass support}
    {u : MarkedDisc (L := support) J 1 B} {k : ℤ}
    (d : GraphDiscNativeMarkedSection (p := p) P J u k)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscNativeMarkedSection (p := p) P J u k := by
  let d' := d.toGraphDiscPhysicalSlicedSection.restrictOpen V hV h0 hVU
  have hsource (x : {x : d.normalization.slice.ker // d.residual x.val = 0})
      (hx : x.val.val ∈ V) : x ∈ d.zeroChart.source := by
    rw [d.zeroChart_source]
    exact hVU hx
  refine {
    toGraphDiscPhysicalSlicedSection := d'
    reference_mark := d.reference_mark
    zeroChart := graphDiscMarkedChartRestrict d.normalization.slice.ker d.residual d.zeroChart V
    zeroChart_source := graphDiscMarkedChartRestrict_source d.normalization.slice.ker
      d.residual d.zeroChart V hV hsource
    zeroChart_at_zero := d.zeroChart_at_zero
    zeroChart_physical := ?_ }
  intro x hx
  have hxV : x.val.val ∈ V := by
    rwa [graphDiscMarkedChartRestrict_source d.normalization.slice.ker d.residual
      d.zeroChart V hV hsource] at hx
  exact d.zeroChart_physical x (hsource x hxV)

/-- Every physical clause survives the simultaneous restriction of the
original physical section and original marked quotient chart. -/
theorem GraphDiscPhysicalGeometry.restrictNativeMarkedOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {brane : BraneData I M}
    {B : DiscClass brane.support} {u : MarkedDisc (L := brane.support) J 1 B} {k : ℤ}
    {d : GraphDiscNativeMarkedSection (p := p) P J u k}
    (h : GraphDiscPhysicalGeometry brane
      d.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscPhysicalGeometry brane
      (d.restrictOpen V hV h0 hVU).toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨fun x hx ↦ h.boundary_tangent x hx.2,
    fun x hx ↦ h.state_variation x hx.2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.frame_bounds
  exact ⟨C, hC, fun x hx ↦ hbound x (hVU hx)⟩

section AmbientRegion

variable {X Y F H' N Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]

/-- An open neighbourhood in a retained linear slice is the restriction
of an ambient open neighbourhood.  Intersecting with the physical tube
keeps zero and imposes both requirements on one full-source domain. -/
theorem graphDisc_exists_ambientSliceRestriction (S : Submodule ℝ X)
    {U : Set X} (hU : IsOpen U) (h0U : (0 : X) ∈ U)
    {region : Set S} (hregion : IsOpen region) (h0region : (0 : S) ∈ region) :
    ∃ V : Set X, IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∀ x : S, x.val ∈ V → x ∈ region := by
  obtain ⟨O, hO, hpre⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hregion
  have h0O : (0 : X) ∈ O := by
    have h : (0 : S) ∈ (Subtype.val ⁻¹' O : Set S) := hpre.symm ▸ h0region
    exact h
  refine ⟨U ∩ O, hU.inter hO, ⟨h0U, h0O⟩, inter_subset_left, ?_⟩
  intro x hx
  rw [← hpre]
  exact hx.2

/-- The literal intrinsic evaluation of a supplied sliced section is
physically realized on the slice of one smaller ambient open tube. Its
evaluation function, derivative and kernel-rank witness are unchanged. -/
theorem GraphDiscNativeEvaluation.exists_ambientRestriction
    {I' : ModelWithCorners ℝ F H'} {embed : N → Z} (S : Submodule ℝ X)
    {U : Set X} {map : S → ℂ → Z} {A : S →L[ℝ] Y}
    (e : GraphDiscNativeEvaluation (X := S) I' embed (Subtype.val ⁻¹' U) map A)
    (hU : IsOpen U) (h0 : (0 : X) ∈ U) :
    ∃ V : Set X, IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∀ x : S, x.val ∈ V → ∃ z : N,
        embed z = map x 1 ∧ z ∈ (extChartAt I' e.centre).source ∧
          e.evaluation x = extChartAt I' e.centre z - extChartAt I' e.centre e.centre := by
  obtain ⟨V, hV, h0V, hVU, hregion⟩ :=
    graphDisc_exists_ambientSliceRestriction S hU h0 e.open_region e.zero_mem
  exact ⟨V, hV, h0V, hVU, fun x hx ↦ e.lift x (hregion x hx)⟩

end AmbientRegion

end JainFirst.NativeInterface.V2
