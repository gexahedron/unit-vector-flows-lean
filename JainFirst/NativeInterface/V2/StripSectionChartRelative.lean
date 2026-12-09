module

public import JainFirst.NativeInterface.V2.Strips
import Mathlib.Topology.Closure

/-! Using exactly the same weighted state coordinates for a new strip equation. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripSectionChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A A' : PairData (form := form)}
  {L₀ L₁ : Set M} {input output : Chord A L₀ L₁}
  (input' output' : Chord A' L₀ L₁)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  (c : StripSectionChart A input output p δ)

/-- The same actual map and frame, on a smaller open state domain and with
the new parameter's completed section. -/
@[expose] def withRelativeSection (U : Set (StripW1p δ c.planes p))
    (sectionMap : StripW1p δ c.planes p → StripLp (E := E) p) :
    StripSectionChart A' input' output' p δ where
  planes := c.planes
  region := U
  core := c.core ∩ U
  map := c.map
  frame := c.frame
  sectionMap := sectionMap

/-- Every geometric, weighted trace, and actual directional derivative clause
of the full-state certificate passes to the new parameter whenever the new
section really is its geometric residual on the retained smooth core. -/
theorem withRelativeSection_realized (lower upper : BraneData I M)
    (hc : c.SectionRealized A input output lower upper)
    (U : Set (StripW1p δ c.planes p)) (hU : IsOpen U) (hsub : U ⊆ c.region)
    (sectionMap : StripW1p δ c.planes p → StripLp (E := E) p)
    (hSmooth : ContDiffOn ℝ ∞ sectionMap U)
    (hResidual : ∀ b ∈ c.core ∩ U, (sectionMap b : ℝ × ℝ → E) =ᵐ[volume.restrict Floer.openStrip]
      fun w ↦ Real.exp (δ * |w.1|) • c.frame b w (stripResidual A' (c.map b) w)) :
    (c.withRelativeSection input' output' U sectionMap).SectionRealized A' input' output' lower upper := by
  rcases hc with ⟨hLower, hUpper, hp, hδ, _, _, hDense, _, hTube, hSmoothCore,
    hL, hR, hTrace, hDeriv, C, hC, hNorm⟩
  refine ⟨hLower, hUpper, hp, hδ, hU, inter_subset_right, ?_, hSmooth, ?_, ?_, ?_, ?_,
    hTrace, ?_, C, hC, ?_⟩
  · intro b hb
    exact mem_closure_iff_frequently.2
      ((mem_closure_iff_frequently.1 (hDense (hsub hb))).and_eventually (hU.mem_nhds hb))
  · obtain ⟨jets, hJets, value, tube, radius, hr, hValue, hCore, hTubeSmooth, hMap, hTubeInj⟩ := hTube
    refine ⟨jets, hJets, value, tube, radius, hr, hValue, fun b hb ↦ hCore b hb.1,
      hTubeSmooth.mono ?_, fun b hb ↦ hMap b (hsub hb), fun b hb ↦ hTubeInj b (hsub hb)⟩
    rintro q ⟨⟨b, hb, hq⟩, hrest⟩
    exact ⟨⟨b, hsub hb, hq⟩, hrest⟩
  · exact fun b hb ↦ ⟨(hSmoothCore b hb.1).1, hResidual b hb⟩
  · exact fun b hb ↦ hL b hb.1
  · exact fun b hb ↦ hR b hb.1
  · exact fun b hb ↦ hDeriv b hb.1
  · exact fun b hb ↦ hNorm b (hsub hb)

end JainFirst.NativeInterface.V2.StripSectionChart
