module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardGaugePullback
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardGaugePullback

/-!
# Restrict the original native C0 contract without changing its source ball

A continuous parameter map pulls back the supplied original source
gauge. Its neighborhood is the literal preimage, and each pulled gauge
is the same original gauge at the induced parameter. The common source
ball, native maps, original tube regions and native compact-open
continuity all transfer unchanged. In particular this applies to
raising the neck threshold along its canonical ray inclusion.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {α β E : Type} [TopologicalSpace α] [TopologicalSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {planes : α → Bool → ℝ → Submodule ℝ E}
  (f : β → α) (hf : Continuous f) (b : β)
  (G : ContinuousWeightedSourceGaugeFamily planes (f b))

/-- The canonical map between the actual gauge neighborhoods. -/
def nativeGaugeParameterInclusion
    (q : (G.pullbackParameters f hf b).neighborhood) : G.neighborhood :=
  ⟨f q.val, q.property⟩

theorem continuous_nativeGaugeParameterInclusion :
    Continuous (nativeGaugeParameterInclusion f hf b G) :=
  (hf.comp continuous_subtype_val).subtype_mk _

@[simp] theorem nativeGaugeParameterInclusion_base :
    nativeGaugeParameterInclusion f hf b G
      ⟨b, (G.pullbackParameters f hf b).base_mem⟩ =
        ⟨f b, G.base_mem⟩ :=
  Subtype.ext rfl

/-- All six original coefficient fields are retained by the existing
pullback construction; in particular this is exactly the original
source gauge at the induced parameter. -/
theorem nativeGaugeParameterInclusion_gauge
    (q : (G.pullbackParameters f hf b).neighborhood) :
    (G.pullbackParameters f hf b).gauge q =
      G.gauge (nativeGaugeParameterInclusion f hf b G q) :=
  G.pullbackParameters_gauge f hf b q

theorem isOpen_nativeParameterNeighborhood
    (N : Set G.neighborhood) (hN : IsOpen N) :
    IsOpen ((nativeGaugeParameterInclusion f hf b G) ⁻¹' N) :=
  hN.preimage (continuous_nativeGaugeParameterInclusion f hf b G)

theorem base_mem_nativeParameterNeighborhood
    (N : Set G.neighborhood) (hb : (⟨f b, G.base_mem⟩ : G.neighborhood) ∈ N) :
    (⟨b, (G.pullbackParameters f hf b).base_mem⟩ :
      (G.pullbackParameters f hf b).neighborhood) ∈
        (nativeGaugeParameterInclusion f hf b G) ⁻¹' N := by
  simpa only [Set.mem_preimage, nativeGaugeParameterInclusion_base] using hb

section Tubes

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} (T : ∀ a : α, SpatialStripTube I (M := M) δ (planes a))
  (hδ : 0 ≤ δ)

/-- The original common closed source ball is regional after the
literal pulled-back source gauge. Its radius is not decreased. -/
theorem nativeParameterPullback_region
    (N : Set G.neighborhood) (ρ : ℝ)
    (hregion : ∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (planes (f b)) 4) ρ) (T q.val).region) :
    ∀ q ∈ (nativeGaugeParameterInclusion f hf b G) ⁻¹' N,
      MapsTo (((G.pullbackParameters f hf b).gauge q).sourceEquiv δ hδ 4)
        (closedBall (0 : StripW1p δ (planes (f b)) 4) ρ)
        (T (f q.val)).region := by
  intro q hq
  rw [nativeGaugeParameterInclusion_gauge f hf b G q]
  exact hregion (nativeGaugeParameterInclusion f hf b G q) hq

/-- Native compact-open continuity transfers to the literal preimage
neighborhood and the same closed ball of the same original base source. -/
theorem nativeParameterPullback_continuousOn
    (N : Set G.neighborhood) (ρ : ℝ)
    (hnative : ContinuousOn
      (fun p : G.neighborhood × StripW1p δ (planes (f b)) 4 ↦
        (T p.1.val).map ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall (0 : StripW1p δ (planes (f b)) 4) ρ)) :
    ContinuousOn
      (fun p : (G.pullbackParameters f hf b).neighborhood ×
          StripW1p δ (planes (f b)) 4 ↦
        (T (f p.1.val)).map
          (((G.pullbackParameters f hf b).gauge p.1).sourceEquiv δ hδ 4 p.2))
      (((nativeGaugeParameterInclusion f hf b G) ⁻¹' N) ×ˢ
        closedBall (0 : StripW1p δ (planes (f b)) 4) ρ) := by
  let k : (G.pullbackParameters f hf b).neighborhood ×
      StripW1p δ (planes (f b)) 4 →
        G.neighborhood × StripW1p δ (planes (f b)) 4 :=
    fun p ↦ (nativeGaugeParameterInclusion f hf b G p.1, p.2)
  have hk : Continuous k :=
    ((continuous_nativeGaugeParameterInclusion f hf b G).comp continuous_fst).prodMk
      continuous_snd
  have hmaps : MapsTo k
      (((nativeGaugeParameterInclusion f hf b G) ⁻¹' N) ×ˢ
        closedBall (0 : StripW1p δ (planes (f b)) 4) ρ)
      (N ×ˢ closedBall (0 : StripW1p δ (planes (f b)) 4) ρ) :=
    fun _ hp ↦ ⟨hp.1, hp.2⟩
  have h := hnative.comp hk.continuousOn hmaps
  refine h.congr ?_
  intro p _hp
  change (T (f p.1.val)).map
      (((G.pullbackParameters f hf b).gauge p.1).sourceEquiv δ hδ 4 p.2) =
    (T (f p.1.val)).map
      ((G.gauge (nativeGaugeParameterInclusion f hf b G p.1)).sourceEquiv δ hδ 4 p.2)
  rw [nativeGaugeParameterInclusion_gauge f hf b G p.1]
  rfl

/-- The native C0 projection of the original local equation contract
pulls back with exactly its existing positive radius and the preimage
of its existing open neighborhood. The source gauge is the literal
`G.pullbackParameters`, not another gauge supplied by existence. -/
theorem HasLocalGaugeNativeC0.pullbackParameters
    (h : HasLocalGaugeNativeC0 T G hδ) :
    HasLocalGaugeNativeC0 (fun q : β ↦ T (f q))
      (G.pullbackParameters f hf b) hδ := by
  obtain ⟨ρ, hρ, N, hN, hb, hregion, hnative⟩ := h
  exact ⟨ρ, hρ, (nativeGaugeParameterInclusion f hf b G) ⁻¹' N,
    isOpen_nativeParameterNeighborhood f hf b G N hN,
    base_mem_nativeParameterNeighborhood f hf b G N hb,
    nativeParameterPullback_region f hf b G T hδ N ρ hregion,
    nativeParameterPullback_continuousOn f hf b G T hδ N ρ hnative⟩

end Tubes

end JainFirst.Unconditional.ContinuationPhysicalPhase
