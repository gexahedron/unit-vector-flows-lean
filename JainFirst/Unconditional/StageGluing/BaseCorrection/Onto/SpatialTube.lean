module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Interfaces

/-!
# The spatial-tube section chart, read through its own tube (package O3)

For an arbitrary spatial strip tube `T` (`Floer/V4/PairExistence/SpatialStripTube.lean:44`) and an arbitrary section
chart `c := T.spatialSectionChart bg U hU g f hg hf A input output` built on it
(`SpatialStripSectionChart.lean:45`), `spatialRealTube` is the `RealTube c` of `Conjugacy/ChartTube.lean:66` whose
tube is `T.tube` itself, with radius `T.radius` and coordinates `val b z := T.value b ⟨z, _⟩` on the closed strip.

This is the target side of the base-stage bridge (package O4), in place of the `selectionTube` of
`Conjugacy/SelectionTube.lean`: with `τ₂ = R.ambient i` the ambient tube and `x₂ = 0` the centre coordinate,

* `vertical_spatialRealTube_zero_apply`, `vertical_spatialRealTube_zero`: on the **whole closed strip** (boundary
  lines included) the ambient fibre derivative at the centre is the ambient differential of the inverse frame of the
  centre state, `vertical τ₂ z 0 = (mfderiv i (stripMap (T.map 0) z)).comp (T.frame 0 z).symm` (the analogue of
  `vertical_selectionTube_zero` and `Fr.matrix_eq`);
* `injective_vertical_spatialRealTube_zero`, `contDiffOn_vertical_spatialRealTube_zero`,
  `contDiffOn_smoothLeftInverse_vertical_spatialRealTube_zero`,
  `smoothLeftInverse_vertical_spatialRealTube_zero_mfderiv`: injectivity, smoothness and the smooth Gram left inverse
  up to the boundary, and the frame as its readout (what `Bridge.lean` got from `Fr.matrix`);
* `exists_norm_vertical_spatialRealTube_zero`: two-sided bounds from the frame bounds of the realized chart and an
  isometric `i` (in place of the compact-range bounds of `Fr.matrix`);
* `mem_planes_lower_iff`, `mem_planes_upper_iff`: the trace planes read through the inverse frame at the centre;
* `spatialRealTube_ambient_zero`, `contDiffOn_spatialRealTube_ambient`, `contDiffAt_spatialRealTube_ambient_zero`
  (the analogues of `selectionTube_zero`, `contDiffOn_selectionTube`), and `zero_jet_ae`, `pointJet_zero`,
  `zero_mem_core_spatialSectionChart` (the data needed to read the target derivative at the state `0`);
* `spatialTubeRealTube`: the frozen acceptance statement `SpatialTubeRealTube` of `Interfaces.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise (cobordismFixedBoundary_smoothLeftInverse
  cobordismFixedBoundary_smoothLeftInverse_left contDiffOn_cobordismFixedBoundary_smoothLeftInverse)
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance baseCorrectionOntoSpatialTubeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-! ## The real tube -/

/-- **The real tube of a spatial-tube section chart**, read through the tube itself: tube `T.tube`, radius
`T.radius`, coordinates `T.value b ⟨z, _⟩` on the closed strip (`0` off it). -/
def spatialRealTube (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z) (U : Set Z)
    (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    RealTube (T.spatialSectionChart bg U hU g f hg hf A input output) where
  val b z := if hz : z ∈ closedStrip then T.value b ⟨z, hz⟩ else 0
  val_add_smul b v t z := by
    by_cases hz : z ∈ closedStrip
    · simp only [hz, dite_true, map_add, map_smul, _root_.add_apply, _root_.smul_apply]
    · simp only [hz, dite_false, smul_zero, add_zero]
  tube := T.tube
  radius := T.radius
  radius_pos := T.radius_pos
  smooth := T.tube_smooth
  map_eq b hb z hz := by
    simp only [hz, dite_true]
    exact ⟨T.value_ball hb _, T.stripMap_eq_tube hb hz⟩
  val_eq ξ v hξ hv z hz := by
    simp only [hz, dite_true]
    exact T.value_smooth ξ v hξ hv ⟨z, hz⟩
  core_smooth b hb := T.core_realized hb

/-! ## Bookkeeping -/

theorem spatialRealTube_tube (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z) (U : Set Z)
    (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    (spatialRealTube T bg U hU g f hg hf A input output).tube = T.tube := by
  rfl

theorem spatialRealTube_radius (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z) (U : Set Z)
    (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    (spatialRealTube T bg U hU g f hg hf A input output).radius = T.radius := by
  rfl

/-- On the closed strip the coordinate is the tube's own value. -/
theorem spatialRealTube_val_apply (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (b : StripW1p δ planes 4) {z : Point} (hz : z ∈ closedStrip) :
    (spatialRealTube T bg U hU g f hg hf A input output).val b z = T.value b ⟨z, hz⟩ := by
  change (if hz : z ∈ closedStrip then T.value b ⟨z, hz⟩ else 0) = _
  simp only [hz, dite_true]

/-- On the closed strip the coordinate is also the bounded extension `fullBoundedValue` used by the section. -/
theorem spatialRealTube_val_eq_fullBoundedValue (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (b : StripW1p δ planes 4) {z : Point} (hz : z ∈ closedStrip) :
    (spatialRealTube T bg U hU g f hg hf A input output).val b z = T.fullBoundedValue b z := by
  rw [spatialRealTube_val_apply T bg U hU g f hg hf A input output b hz, T.fullBoundedValue_apply,
    show closedStripValuePoint z = ⟨z, hz⟩ from Subtype.ext (closedStripValuePoint_coe hz)]

/-- The coordinate of the centre state vanishes (everywhere). -/
theorem spatialRealTube_val_zero (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) (z : Point) :
    (spatialRealTube T bg U hU g f hg hf A input output).val 0 z = 0 := by
  change (if hz : z ∈ closedStrip then T.value 0 ⟨z, hz⟩ else 0) = 0
  by_cases hz : z ∈ closedStrip
  · simp only [hz, dite_true, map_zero, _root_.zero_apply]
  · simp only [hz, dite_false]

/-- The centre map is the zero section of the tube, at every point of the plane. -/
theorem stripMap_zero_eq_tube (T : SpatialStripTube I (M := M) δ planes) (z : Point) :
    stripMap (T.map 0) z = T.tube (z, 0) := by
  change T.map 0 (stripParameter z.1, chordParameter z.2) = _
  rw [T.map_zero, T.compactTube_pullback]

/-- The inverse frame of the centre state is the fibre differential of the tube at `0`, on the closed strip. -/
theorem frame_zero_symm_apply (T : SpatialStripTube I (M := M) δ planes) {z : Point}
    (hz : z ∈ closedStrip) (e : E) :
    ((T.frame 0 z).symm e : E) = (mfderiv 𝓘(ℝ, E) I (fun y ↦ T.tube (z, y)) 0 e : E) := by
  have h0 : T.value 0 ⟨z, hz⟩ = 0 := by
    simp only [map_zero, _root_.zero_apply]
  have h1 := congrArg (fun a : E ≃L[ℝ] E ↦ a.symm e) (T.frame_eq_tubeFrame T.zero_mem_region hz)
  refine h1.trans ((T.tube_frame_symm z _ _ e).trans ?_)
  have key : ∀ y : E, y = 0 →
      (mfderiv 𝓘(ℝ, E) I (fun b ↦ T.tube (z, b)) y e : E) =
        mfderiv 𝓘(ℝ, E) I (fun b ↦ T.tube (z, b)) 0 e := by
    rintro y rfl; rfl
  exact key _ h0

/-- The chart is the tube's chart: its maps, frames, region, core, planes and section are those of `T`. -/
theorem spatialSectionChart_map (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (b : StripW1p δ planes 4) :
    (T.spatialSectionChart bg U hU g f hg hf A input output).map b = T.map b := by
  rfl

theorem spatialSectionChart_frame (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (b : StripW1p δ planes 4) (z : Point) (v : TangentSpace I (stripMap (T.map b) z)) :
    (T.spatialSectionChart bg U hU g f hg hf A input output).frame b z v = T.frame b z v := by
  rfl

theorem spatialSectionChart_sectionMap (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    (T.spatialSectionChart bg U hU g f hg hf A input output).sectionMap =
      T.spatialSection bg U hU g f hg hf := by
  rfl

theorem spatialSectionChart_planes (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    (T.spatialSectionChart bg U hU g f hg hf A input output).planes = planes := by
  rfl

/-- The centre state is in the core of the chart. -/
theorem zero_mem_core_spatialSectionChart (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    (0 : StripW1p δ planes 4) ∈ (T.spatialSectionChart bg U hU g f hg hf A input output).core :=
  T.zero_mem_core

/-- The centre state is in the region of the chart. -/
theorem zero_mem_region_spatialSectionChart (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁) :
    (0 : StripW1p δ planes 4) ∈ (T.spatialSectionChart bg U hU g f hg hf A input output).region :=
  T.zero_mem_region

/-- The jet of the centre state is the jet of the zero field. -/
theorem zero_jet_ae (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    (((0 : StripW1p δ planes 4).val : Point → E × E × E)) =ᵐ[μ] stripJet δ (fun _ : Point ↦ (0 : E)) :=
  (Lp.coeFn_zero (E × E × E) 4 μ).trans (Eventually.of_forall fun w ↦ by
    simp [stripJet]
    rfl)

/-- The pointwise jet of the zero field. -/
theorem pointJet_zero (z : Point) : pointJet (fun _ : Point ↦ (0 : E)) z = 0 := by
  simp [pointJet]

/-! ## The ambient tube at the centre -/

section Ambient

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The centre of the ambient tube** is the embedded centre map (every point; analogue of
`selectionTube_zero`). -/
theorem spatialRealTube_ambient_zero (T : SpatialStripTube I (M := M) δ planes) (bg : Point →ᵇ Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (z : Point) :
    (spatialRealTube T bg U hU g f hg hf A input output).ambient i (z, 0) = i (stripMap (T.map 0) z) := by
  change i (T.tube (z, 0)) = _
  rw [stripMap_zero_eq_tube]

/-- The ambient tube is smooth on the closed strip times the fibre ball (analogue of `contDiffOn_selectionTube`). -/
theorem contDiffOn_spatialRealTube_ambient (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) :
    ContDiffOn ℝ ∞ ((spatialRealTube T bg U hU g f hg hf A input output).ambient i)
      (closedStrip ×ˢ ball 0 T.radius) :=
  (spatialRealTube T bg U hU g f hg hf A input output).contDiffOn_ambient i hi

/-- At interior points the ambient tube is smooth at the centre. -/
theorem contDiffAt_spatialRealTube_ambient_zero (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {z : Point} (hz : z ∈ openStrip) :
    ContDiffAt ℝ ∞ ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) (z, 0) :=
  (contDiffOn_spatialRealTube_ambient T bg U hU g f hg hf A input output i hi).contDiffAt
    (prod_mem_nhds (closedStrip_mem_nhds hz) (isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)))

/-- **The global identity, pointwise.** At every point of the closed strip (boundary lines included) and for
every vector, the ambient fibre derivative of the tube at the centre is the ambient differential of the inverse
frame of the centre state (analogue of `Fr.matrix_eq`). -/
theorem vertical_spatialRealTube_zero_apply (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {z : Point} (hz : z ∈ closedStrip) (e : E) :
    vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0 e =
      mfderiv I 𝓘(ℝ, W) i (stripMap (T.map 0) z) ((T.frame 0 z).symm e) := by
  rw [(spatialRealTube T bg U hU g f hg hf A input output).vertical_ambient_apply i hi hz
    (mem_ball_self T.radius_pos) e, frame_zero_symm_apply T hz e]
  exact RealTube.mfderiv_congr_point i (stripMap_zero_eq_tube T z).symm _

/-- **The global identity** (analogue of `vertical_selectionTube_zero`): on the closed strip,
`vertical τ₂ z 0 = (mfderiv i (stripMap (T.map 0) z)).comp (T.frame 0 z).symm`. -/
theorem vertical_spatialRealTube_zero (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {z : Point} (hz : z ∈ closedStrip) :
    vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0 =
      (mfderiv I 𝓘(ℝ, W) i (stripMap (T.map 0) z)).comp
        ((T.frame 0 z).symm : E →L[ℝ] TangentSpace I (stripMap (T.map 0) z)) :=
  ContinuousLinearMap.ext fun e ↦
    vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz e

/-- The global identity read in the other direction: the fibre derivative at the centre sends the frame of a tangent
vector to its ambient image, on the closed strip. -/
theorem vertical_spatialRealTube_zero_frame_apply (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {z : Point} (hz : z ∈ closedStrip)
    (v : TangentSpace I (stripMap (T.map 0) z)) :
    vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0 (T.frame 0 z v) =
      mfderiv I 𝓘(ℝ, W) i (stripMap (T.map 0) z) v := by
  rw [vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **Injectivity on the closed strip** (analogue of the injectivity of `Fr.matrix`). -/
theorem injective_vertical_spatialRealTube_zero (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    {z : Point} (hz : z ∈ closedStrip) :
    Injective (vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0) := by
  intro e e' h
  rw [vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz e,
    vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz e'] at h
  exact (T.frame 0 z).symm.injective (hiInj _ h)

/-- **Smoothness up to the boundary** (analogue of `Fr.matrix_smooth`). -/
theorem contDiffOn_vertical_spatialRealTube_zero (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) :
    ContDiffOn ℝ ∞ (fun z ↦ vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0)
      closedStrip :=
  contDiffOn_vertical_along (x := fun _ : Point ↦ (0 : E))
    (contDiffOn_spatialRealTube_ambient T bg U hU g f hg hf A input output i hi)
    uniqueDiffOn_closedStrip contDiffOn_const (fun _ _ ↦ mem_ball_self T.radius_pos)

/-- **The smooth Gram left inverse up to the boundary** (analogue of `hLs` in `Bridge.lean`). -/
theorem contDiffOn_smoothLeftInverse_vertical_spatialRealTube_zero
    (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x)) :
    ContDiffOn ℝ ∞ (fun z ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0)) closedStrip :=
  contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
    (contDiffOn_vertical_spatialRealTube_zero T bg U hU g f hg hf A input output i hi)
    (fun _ hz ↦ injective_vertical_spatialRealTube_zero T bg U hU g f hg hf A input output i hi hiInj hz)

/-- **The frame of the centre state is the Gram readout of the ambient differential**, on the closed strip. -/
theorem smoothLeftInverse_vertical_spatialRealTube_zero_mfderiv
    (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    {z : Point} (hz : z ∈ closedStrip) (v : TangentSpace I (stripMap (T.map 0) z)) :
    cobordismFixedBoundary_smoothLeftInverse
        (vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0)
        (mfderiv I 𝓘(ℝ, W) i (stripMap (T.map 0) z) v) = T.frame 0 z v := by
  have h := vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz (T.frame 0 z v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact cobordismFixedBoundary_smoothLeftInverse_left _
    (injective_vertical_spatialRealTube_zero T bg U hU g f hg hf A input output i hi hiInj hz) _

/-- **Two-sided bounds on the closed strip** (in place of the compact-range bounds of `Fr.matrix`): from the frame
bounds `sr_norm` of the realized chart and an isometric `i`. -/
theorem exists_norm_vertical_spatialRealTube_zero (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hiNorm : ∀ (x : M) (v : TangentSpace I x), ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    {lower upper : BraneData I M}
    (hc : (T.spatialSectionChart bg U hU g f hg hf A input output).SectionRealized A input output
      lower upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedStrip, ∀ e : E,
      ‖vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0 e‖ ≤ C * ‖e‖ ∧
        ‖e‖ ≤ C * ‖vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0 e‖ := by
  obtain ⟨C, hC, hN⟩ := sr_norm hc
  refine ⟨C, hC, fun z hz e ↦ ?_⟩
  have hn : ‖T.frame 0 z ((T.frame 0 z).symm e)‖ ≤
        C * ‖tangentSpaceCastModel I (stripMap (T.map 0) z) ((T.frame 0 z).symm e)‖ ∧
      ‖tangentSpaceCastModel I (stripMap (T.map 0) z) ((T.frame 0 z).symm e)‖ ≤
        C * ‖T.frame 0 z ((T.frame 0 z).symm e)‖ :=
    hN 0 T.zero_mem_region z hz _
  rw [ContinuousLinearEquiv.apply_symm_apply] at hn
  have hv : ‖vertical ((spatialRealTube T bg U hU g f hg hf A input output).ambient i) z 0 e‖ =
      ‖tangentSpaceCastModel I (stripMap (T.map 0) z) ((T.frame 0 z).symm e)‖ := by
    have h := hiNorm (stripMap (T.map 0) z) ((T.frame 0 z).symm e)
    rw [mvfderiv_apply_eq_mfderiv_apply] at h
    rw [vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz e]
    exact h
  rw [hv]
  exact ⟨hn.2, hn.1⟩

/-! ## Trace planes at the centre -/

/-- The lower trace plane, read through the inverse frame of the centre state. -/
theorem mem_planes_lower_iff (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    {lower upper : BraneData I M}
    (hc : (T.spatialSectionChart bg U hU g f hg hf A input output).SectionRealized A input output
      lower upper) (s : ℝ) (e : E) :
    e ∈ planes false s ↔
      lower.TangentAt (stripMap (T.map 0) (s, 0)) ((T.frame 0 (s, 0)).symm e) := by
  have h : T.frame 0 (s, 0) ((T.frame 0 (s, 0)).symm e) ∈ planes false s ↔
      lower.TangentAt (stripMap (T.map 0) (s, 0)) ((T.frame 0 (s, 0)).symm e) :=
    sr_lower hc 0 T.zero_mem_core s _
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

/-- The upper trace plane, read through the inverse frame of the centre state. -/
theorem mem_planes_upper_iff (T : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius))
    (A : StripData form) {L₀ L₁ : Set M} (input output : HamiltonianChord A L₀ L₁)
    {lower upper : BraneData I M}
    (hc : (T.spatialSectionChart bg U hU g f hg hf A input output).SectionRealized A input output
      lower upper) (s : ℝ) (e : E) :
    e ∈ planes true s ↔
      upper.TangentAt (stripMap (T.map 0) (s, 1)) ((T.frame 0 (s, 1)).symm e) := by
  have h : T.frame 0 (s, 1) ((T.frame 0 (s, 1)).symm e) ∈ planes true s ↔
      upper.TangentAt (stripMap (T.map 0) (s, 1)) ((T.frame 0 (s, 1)).symm e) :=
    sr_upper hc 0 T.zero_mem_core s _
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

end Ambient

/-! ## The frozen acceptance statement -/

/-- **Package O3** (`SpatialTubeRealTube`, `Interfaces.lean`): the real tube of every spatial-tube section chart,
read through `T.tube`, with the global identity of its ambient fibre derivative at the centre on the closed strip. -/
theorem spatialTubeRealTube : SpatialTubeRealTube := by
  unfold SpatialTubeRealTube
  intro E H M Z _ _ _ _ _ I _ _ _ _ _ _ form A L₀ L₁ input output δ planes T bg U hU g f hg hf
  refine ⟨spatialRealTube T bg U hU g f hg hf A input output, rfl, rfl,
    fun z _ ↦ spatialRealTube_val_zero T bg U hU g f hg hf A input output z, ?_⟩
  intro W _ _ _ i hi z hz e
  rw [spatialRealTube_val_zero T bg U hU g f hg hf A input output z]
  exact vertical_spatialRealTube_zero_apply T bg U hU g f hg hf A input output i hi hz e

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
