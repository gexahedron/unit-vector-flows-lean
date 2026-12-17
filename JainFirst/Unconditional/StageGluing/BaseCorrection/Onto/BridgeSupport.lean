module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.SpatialTube
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ChartTubeH
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Transfer

/-!
# Auxiliary lemmas for the base-stage bridge (package O4)

Small generic pieces of the proof of `Conjugacy/Bridge.lean:100–392`, isolated so that the bridge of package O4
(`Onto/Bridge.lean`) can use two realized charts (no ambient frame `Fr` of a fixed-boundary selection):

* `injective_mfderiv_of_isometric`: an ambient map with isometric differential has injective differential;
* `smoothLeftInverse_apply_of_exists`: the Gram left inverse is a left inverse on the range (copy of
  `Conjugacy.apply_smoothLeftInverse_of_exists`, `Bridge.lean:60`, to avoid importing the cobordism bridge);
* `norm_vertical_le_of_frame_identity`: a fibre derivative that is the ambient differential of the inverse frame of a
  realized chart is bounded with bounded inverse, with the constant of `sr_norm` (in place of the compact-range
  bounds of `Fr.matrix`, which have no analogue on the non-compact strip);
* `brane_tangentAt_of_eq`: transport of a brane tangency along equal base points and equal model vectors;
* `exists_vertical_gauge`: the essentially bounded gauge `G = L(V₁) ∘ V₂` with essentially bounded pointwise left
  inverse `G' = L(V₂) ∘ V₁`, for two fibre-derivative fields with equal ranges and two-sided bounds on the open
  strip (the `G`, `G'` of `Bridge.lean:181–264`, with `Fr.matrix` replaced by the target fibre derivative).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise (cobordismFixedBoundary_smoothLeftInverse
  cobordismFixedBoundary_smoothLeftInverse_left contDiffOn_cobordismFixedBoundary_smoothLeftInverse)
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance bo4BridgeSupportFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- An ambient map whose differential is isometric for the model norms has injective differential. -/
theorem injective_mfderiv_of_isometric {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] (i : M → W)
    (hiNorm : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖) (x : M) :
    Injective (mfderiv I 𝓘(ℝ, W) i x) := by
  intro a b h
  have h1 := hiNorm x (a - b)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h1
  have h2 : mfderiv I 𝓘(ℝ, W) i x (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [h2, norm_zero] at h1
  have h3 : tangentSpaceCastModel I x (a - b) = 0 := norm_eq_zero.1 h1.symm
  have h4 : a - b = 0 := (tangentSpaceCastModel I x).injective (h3.trans (map_zero _).symm)
  exact sub_eq_zero.1 h4

/-- The Gram left inverse is a left inverse on the range. -/
theorem smoothLeftInverse_apply_of_exists {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : E →L[ℝ] W} (hL : Injective L) {y : W} (hy : ∃ a, L a = y) :
    L (cobordismFixedBoundary_smoothLeftInverse L y) = y := by
  obtain ⟨a, rfl⟩ := hy
  rw [cobordismFixedBoundary_smoothLeftInverse_left L hL a]

/-- **Two-sided bounds from the frame bounds of a realized chart.** If a linear map `V : E → W` is, at a point `z`
of the closed strip, the ambient differential (of an isometric `i`) of the inverse frame of a state `b` of the region,
then `V` is bounded with bounded inverse, with the constant `C` of `sr_norm`. -/
theorem norm_vertical_le_of_frame_identity {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} {C : ℝ}
    (hN : ∀ b ∈ c.region, ∀ w ∈ closedStrip, ∀ v,
      ‖c.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (c.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (c.map b) w) v‖ ≤ C * ‖c.frame b w v‖)
    (i : M → W)
    (hiNorm : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.region) {z : Point} (hz : z ∈ closedStrip)
    {V : E →L[ℝ] W}
    (hV : ∀ e : E, V e = mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) ((c.frame b z).symm e))
    (e : E) :
    ‖V e‖ ≤ C * ‖e‖ ∧ ‖e‖ ≤ C * ‖V e‖ := by
  have hn := hN b hb z hz ((c.frame b z).symm e)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hn
  have hv : ‖V e‖ = ‖tangentSpaceCastModel I (stripMap (c.map b) z) ((c.frame b z).symm e)‖ := by
    have h := hiNorm (stripMap (c.map b) z) ((c.frame b z).symm e)
    rw [mvfderiv_apply_eq_mfderiv_apply] at h
    rw [hV e]
    exact h
  rw [hv]
  exact ⟨hn.2, hn.1⟩

/-- Transport of a brane tangency along equal base points and equal model vectors. -/
theorem brane_tangentAt_of_eq {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    (bd : BraneData I M) {x x' : M} (h : x = x') {v : TangentSpace I x} {v' : TangentSpace I x'}
    (hv : (v : E) = (v' : E)) (hb : bd.TangentAt x v) : bd.TangentAt x' v' := by
  subst h
  have hv' : v' = v := hv.symm
  subst hv'
  exact hb

/-- **The gauge of the bridge.** Two continuous fields of injective maps `V₁ V₂ : Point → (E →L[ℝ] W)` with the same
range at every point of the open strip and two-sided bounds there give an essentially bounded field
`G = L(V₁) ∘ V₂` with an essentially bounded pointwise left inverse `G'` (here `L` is the Gram left inverse). -/
theorem exists_vertical_gauge {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {V₁ V₂ : Point → E →L[ℝ] W}
    (h₁c : ContinuousOn V₁ openStrip) (h₂c : ContinuousOn V₂ openStrip)
    (h₁i : ∀ z ∈ openStrip, Injective (V₁ z)) (h₂i : ∀ z ∈ openStrip, Injective (V₂ z))
    (h₁₂ : ∀ z ∈ openStrip, ∀ v : E, ∃ a, V₁ z a = V₂ z v)
    (h₂₁ : ∀ z ∈ openStrip, ∀ v : E, ∃ a, V₂ z a = V₁ z v)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ z ∈ openStrip, ∀ e : E, ‖V₁ z e‖ ≤ C₁ * ‖e‖ ∧ ‖e‖ ≤ C₁ * ‖V₁ z e‖)
    (hb₂ : ∀ z ∈ openStrip, ∀ e : E, ‖V₂ z e‖ ≤ C₂ * ‖e‖ ∧ ‖e‖ ≤ C₂ * ‖V₂ z e‖) :
    ∃ G G' : Lp (E →L[ℝ] E) ∞ μ, (∀ᵐ z ∂μ, ∀ v, G' z (G z v) = v) ∧
      ∀ᵐ z ∂μ, ∀ v, G z v = cobordismFixedBoundary_smoothLeftInverse (V₁ z) (V₂ z v) := by
  let g : Point → E →L[ℝ] E := fun z ↦ (cobordismFixedBoundary_smoothLeftInverse (V₁ z)).comp (V₂ z)
  let g' : Point → E →L[ℝ] E := fun z ↦ (cobordismFixedBoundary_smoothLeftInverse (V₂ z)).comp (V₁ z)
  have hopen : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hL₁ : ContinuousOn (fun z ↦ cobordismFixedBoundary_smoothLeftInverse (V₁ z)) openStrip :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp h₁c (fun z hz ↦ h₁i z hz)
  have hL₂ : ContinuousOn (fun z ↦ cobordismFixedBoundary_smoothLeftInverse (V₂ z)) openStrip :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp h₂c (fun z hz ↦ h₂i z hz)
  have hgc : ContinuousOn g openStrip := hL₁.clm_comp h₂c
  have hg'c : ContinuousOn g' openStrip := hL₂.clm_comp h₁c
  have hg_apply : ∀ z ∈ openStrip, ∀ v a, V₁ z a = V₂ z v → g z v = a := by
    intro z hz v a ha
    simp only [g, ContinuousLinearMap.comp_apply]
    rw [← ha, cobordismFixedBoundary_smoothLeftInverse_left _ (h₁i z hz)]
  have hg'_apply : ∀ z ∈ openStrip, ∀ v a, V₂ z a = V₁ z v → g' z v = a := by
    intro z hz v a ha
    simp only [g', ContinuousLinearMap.comp_apply]
    rw [← ha, cobordismFixedBoundary_smoothLeftInverse_left _ (h₂i z hz)]
  have hgb : ∀ z ∈ openStrip, ‖g z‖ ≤ C₁ * C₂ := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₁ hC₂) fun v ↦ ?_
    obtain ⟨a, ha⟩ := h₁₂ z hz v
    rw [hg_apply z hz v a ha]
    calc ‖a‖ ≤ C₁ * ‖V₁ z a‖ := (hb₁ z hz a).2
      _ = C₁ * ‖V₂ z v‖ := by rw [ha]
      _ ≤ C₁ * (C₂ * ‖v‖) := mul_le_mul_of_nonneg_left (hb₂ z hz v).1 hC₁
      _ = C₁ * C₂ * ‖v‖ := by ring
  have hg'b : ∀ z ∈ openStrip, ‖g' z‖ ≤ C₂ * C₁ := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₂ hC₁) fun v ↦ ?_
    obtain ⟨a, ha⟩ := h₂₁ z hz v
    rw [hg'_apply z hz v a ha]
    calc ‖a‖ ≤ C₂ * ‖V₂ z a‖ := (hb₂ z hz a).2
      _ = C₂ * ‖V₁ z v‖ := by rw [ha]
      _ ≤ C₂ * (C₁ * ‖v‖) := mul_le_mul_of_nonneg_left (hb₁ z hz v).1 hC₂
      _ = C₂ * C₁ * ‖v‖ := by ring
  have hgg' : ∀ z ∈ openStrip, ∀ v, g' z (g z v) = v := by
    intro z hz v
    obtain ⟨a, ha⟩ := h₁₂ z hz v
    rw [hg_apply z hz v a ha]
    exact hg'_apply z hz a v ha.symm
  have hgm : MemLp g ∞ μ := memLp_top_of_bound (hgc.aestronglyMeasurable hopen) (C₁ * C₂)
    (by filter_upwards [openStrip_ae] with z hz; exact hgb z hz)
  have hg'm : MemLp g' ∞ μ := memLp_top_of_bound (hg'c.aestronglyMeasurable hopen) (C₂ * C₁)
    (by filter_upwards [openStrip_ae] with z hz; exact hg'b z hz)
  refine ⟨hgm.toLp g, hg'm.toLp g', ?_, ?_⟩
  · filter_upwards [hgm.coeFn_toLp, hg'm.coeFn_toLp, openStrip_ae] with z h₁ h₂ hz v
    rw [h₁, h₂]
    exact hgg' z hz v
  · filter_upwards [hgm.coeFn_toLp] with z h₁ v
    rw [h₁]
    rfl

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
