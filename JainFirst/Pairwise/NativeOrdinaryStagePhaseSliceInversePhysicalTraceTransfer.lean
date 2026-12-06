module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseFactorTrace
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.BridgeSupport
public import JainFirst.Unconditional.Polygon.Torus.ConstantDartFrames

/-! The two actual base zero-state physical vertical maps identify the
full allowed trace planes, even though only one of the charts supplies
its all-vector vertical formula directly on the boundary. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Unconditional.CylindricalRegularity.Conjugacy
open Unconditional.StageGluing.BaseCorrection.Onto
open Unconditional.Polygon.Torus (closedStrip_subset_closure_openStrip)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "bdPt" side:max s:max => ((s, if side then (1 : ℝ) else 0) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem open_subset_closed :
    (openStrip : Set Point) ⊆ Floer.closedStrip := fun _ h ↦ Ioo_subset_Icc_self h

section Vertical

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Lower bounds on the open strip and smoothness through its boundary
give genuine injectivity of the ambient vertical map on both edges. -/
theorem injective_vertical_on_closed
    (V : Point → E →L[ℝ] W)
    (hc : ContinuousOn V Floer.closedStrip) {B : ℝ}
    (h : ∀ z ∈ openStrip, ∀ e, ‖e‖ ≤ B * ‖V z e‖) :
    ∀ z ∈ Floer.closedStrip, Injective (V z) := by
  intro z hz a b hab
  have hn : ‖a - b‖ ≤ B * ‖V z (a-b)‖ := by
    let L : Set Point := Floer.closedStrip ∩ (fun w ↦ B * ‖V w (a-b)‖) ⁻¹' Ici ‖a-b‖
    have hc' : ContinuousOn (fun w ↦ B * ‖V w (a-b)‖) Floer.closedStrip :=
      continuousOn_const.mul (hc.clm_apply continuousOn_const).norm
    have hL : IsClosed L := hc'.preimage_isClosed_of_isClosed
      (isClosed_Icc.preimage continuous_snd) isClosed_Ici
    have hsub : (openStrip : Set Point) ⊆ L := by
      intro w hw
      change w ∈ Floer.closedStrip ∧ ‖a-b‖ ≤ B * ‖V w (a-b)‖
      exact ⟨open_subset_closed hw,h w hw (a-b)⟩
    exact (closure_minimal hsub hL (closedStrip_subset_closure_openStrip hz)).2
  rw [map_sub,hab,sub_self,norm_zero,mul_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- The ambient fibre images agree on the closed strip by smooth
extension of the usual product-frame identity in the interior. -/
theorem vertical_leftInverse_identity_on_closed
    (V₁ V₂ : Point → E →L[ℝ] W)
    (h₁ : ContDiffOn ℝ ∞ V₁ Floer.closedStrip) (h₂ : ContDiffOn ℝ ∞ V₂ Floer.closedStrip)
    (hi : ∀ z ∈ Floer.closedStrip, Injective (V₁ z))
    (h : ∀ z ∈ openStrip, ∀ e, ∃ a, V₁ z a = V₂ z e) :
    ∀ z ∈ Floer.closedStrip, ∀ e,
      V₁ z (cobordismFixedBoundary_smoothLeftInverse (V₁ z) (V₂ z e)) = V₂ z e := by
  intro z hz e
  have hL := contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp h₁ hi
  have hEq : EqOn
      (fun z ↦ V₁ z (cobordismFixedBoundary_smoothLeftInverse (V₁ z) (V₂ z e)))
      (fun z ↦ V₂ z e) openStrip :=
    fun z hz ↦ smoothLeftInverse_apply_of_exists (hi z (open_subset_closed hz)) (h z hz e)
  exact (hEq.of_subset_closure
    (h₁.continuousOn.clm_apply (hL.continuousOn.clm_apply
      (h₂.continuousOn.clm_apply continuousOn_const)))
    (h₂.continuousOn.clm_apply continuousOn_const) open_subset_closed
    closedStrip_subset_closure_openStrip) hz

end Vertical

section Trace

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁}
    (i : M → W) {δ : ℝ}
    {lower upper : BraneData I M}
    {c₁ c₂ : StripSectionChart A input output 4 δ}
    (hc₁ : c₁.SectionRealized A input output lower upper)
    (hc₂ : c₂.SectionRealized A input output lower upper)
    {b₁ : StripW1p δ c₁.planes 4} (hb₁ : b₁ ∈ c₁.core)
    {b₂ : StripW1p δ c₂.planes 4} (hb₂ : b₂ ∈ c₂.core)
    (hmap : c₁.map b₁ = c₂.map b₂)

private theorem realized_frame_boundary
    (side : Bool) (s : ℝ) (c : StripSectionChart A input output 4 δ)
    (hc : c.SectionRealized A input output lower upper)
    (b : StripW1p δ c.planes 4) (hb : b ∈ c.core)
    (v : TangentSpace I (stripMap (c.map b) (bdPt side s))) :
    c.frame b (bdPt side s) v ∈ c.planes side s ↔
      (if side then upper else lower).TangentAt (stripMap (c.map b) (bdPt side s)) v := by
  cases side
  · exact sr_lower hc b hb s v
  · exact sr_upper hc b hb s v

include hc₁ hc₂ hb₁ hb₂ hmap in
/-- Count the actual two chart boundary-plane dimensions by the
common brane tangency, without any ambient normal-plane convention. -/
theorem realized_sameMap_finrank_boundary (side : Bool) (s : ℝ) :
    Module.finrank ℝ (c₁.planes side s) = Module.finrank ℝ (c₂.planes side s) := by
  let z := bdPt side s
  have hp : stripMap (c₁.map b₁) z = stripMap (c₂.map b₂) z := congrArg (fun m ↦ stripMap m z) hmap
  let e : E ≃L[ℝ] E := (c₁.frame b₁ z).symm.trans (c₂.frame b₂ z)
  have he (v : E) : e v ∈ c₂.planes side s ↔ v ∈ c₁.planes side s := by
    change c₂.frame b₂ z ((c₁.frame b₁ z).symm v) ∈ c₂.planes side s ↔ _
    rw [realized_frame_boundary side s c₂ hc₂ b₂ hb₂]
    have h₁ := realized_frame_boundary side s c₁ hc₁ b₁ hb₁ ((c₁.frame b₁ z).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h₁
    rw [h₁]
    constructor
    · exact brane_tangentAt_of_eq _ hp.symm rfl
    · exact brane_tangentAt_of_eq _ hp rfl
  have hm : (c₁.planes side s).map e.toLinearEquiv.toLinearMap = c₂.planes side s := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (he w).2 hw
    · intro hv
      refine ⟨e.symm v,(he _).1 ?_,e.apply_symm_apply v⟩
      rwa [e.apply_symm_apply]
  rw [← hm,LinearEquiv.finrank_map_eq]

include hc₁ hc₂ hb₁ hb₂ hmap in
/-- The reverse map sends each *actual* retained-chart allowed trace
vector into the original product plane. The forward inclusion is
proved by realizing every product boundary vector by an honest smooth
compact core test; the reverse inclusion uses equal actual dimensions. -/
theorem reverse_productTrace_of_actual_vertical
    (hSpans : HasSmoothTraceSpans c₁.planes)
    (V₁ V₂ : Point → E →L[ℝ] W)
    (h₁ : ∀ z ∈ Floer.closedStrip, Injective (V₁ z))
    (h₂ : ∀ z ∈ Floer.closedStrip, Injective (V₂ z))
    (h₁₂ : ∀ z ∈ Floer.closedStrip, ∀ e,
      V₁ z (cobordismFixedBoundary_smoothLeftInverse (V₁ z) (V₂ z e)) = V₂ z e)
    (h₂₁ : ∀ z ∈ Floer.closedStrip, ∀ e,
      V₂ z (cobordismFixedBoundary_smoothLeftInverse (V₂ z) (V₁ z e)) = V₁ z e)
    (h₁real : ∀ z ∈ Floer.closedStrip, ∀ (η : Point → E) (v : StripW1p δ c₁.planes 4),
      ContDiffOn ℝ ∞ η Floer.closedStrip → (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ η →
      V₁ z (η z) = mfderiv I 𝓘(ℝ, W) i (stripMap (c₁.map b₁) z) ((c₁.frame b₁ z).symm (η z)))
    (h₂real : ∀ z ∈ Floer.closedStrip, ∀ e,
      V₂ z e = mfderiv I 𝓘(ℝ, W) i (stripMap (c₂.map b₂) z) ((c₂.frame b₂ z).symm e))
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x)) :
    ∀ side s, MapsTo
      (fun e ↦ cobordismFixedBoundary_smoothLeftInverse (V₁ (bdPt side s)) (V₂ (bdPt side s) e))
      (c₂.planes side s : Set E) (c₁.planes side s : Set E) := by
  intro side s
  let z := bdPt side s
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z,Floer.closedStrip]
  let g : E →L[ℝ] E := (cobordismFixedBoundary_smoothLeftInverse (V₁ z)).comp (V₂ z)
  let f : E →L[ℝ] E := (cobordismFixedBoundary_smoothLeftInverse (V₂ z)).comp (V₁ z)
  have hcg (e : E) : V₁ z (g e) = V₂ z e := h₁₂ z hz e
  have hcf (e : E) : V₂ z (f e) = V₁ z e := h₂₁ z hz e
  let F : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse f g
    (fun e ↦ h₁ z hz ((hcg (f e)).trans (hcf e)))
    (fun e ↦ h₂ z hz ((hcf (g e)).trans (hcg e)))
  apply reverse_mapsTo_trace_of_finrank_eq F
    (c₁.planes side s) (c₂.planes side s) (realized_sameMap_finrank_boundary hc₁ hc₂ hb₁ hb₂ hmap side s)
  intro w hw
  obtain ⟨q,hq,hqMem,hqs⟩ := hSpans side s w hw
  obtain ⟨η,k,hη,-,-,hJet,hAt⟩ :=
    exists_stripWeightedCoreBoundaryValue δ c₁.planes s w q hq hqMem hqs
  have hv := h₁real z hz η k hη hJet
  change η z = w at hAt
  rw [hAt] at hv
  have hp : stripMap (c₁.map b₁) z = stripMap (c₂.map b₂) z := congrArg (fun m ↦ stripMap m z) hmap
  have hg (e : E) :
      V₂ z e = mfderiv I 𝓘(ℝ, W) i (stripMap (c₁.map b₁) z) ((c₂.frame b₂ z).symm e) :=
    (h₂real z hz e).trans (RealTube.mfderiv_congr_point i hp.symm _)
  have hTanVec := hi (stripMap (c₁.map b₁) z) ((hg (f w)).symm.trans ((hcf w).trans hv))
  have hl : (if side then upper else lower).TangentAt
      (stripMap (c₁.map b₁) z) ((c₁.frame b₁ z).symm w) := by
    apply (realized_frame_boundary side s c₁ hc₁ b₁ hb₁ _).1
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hr : (if side then upper else lower).TangentAt
      (stripMap (c₂.map b₂) z) ((c₂.frame b₂ z).symm (f w)) :=
    brane_tangentAt_of_eq _ hp hTanVec.symm hl
  have hmem := (realized_frame_boundary side s c₂ hc₂ b₂ hb₂ _).2 hr
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hmem

end Trace

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.reverse_productTrace_of_actual_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.reverse_productTrace_of_actual_vertical
