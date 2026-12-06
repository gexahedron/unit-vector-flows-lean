module

public import JainFirst.Pairwise.NativeTrineRegionalZeroData
public import JainFirst.Pairwise.TrineSpatialGluingConvergence

/-!
# Physical convergence of arbitrary small regional trine zeros

The original weighted Sobolev readout bounds every regional state by its
own norm. Any common bound tending to zero therefore gives the original
two component limits. The bound is independent of the right inverse used
to obtain the zero; in particular its constant need not be controlled by
the bound stored in the original inverse family.

All statements preserve the literal tube, offset, original positive weight,
full chord paths and supplied zeros. No continuity of the selection in the
neck length, native recovery or compactification is a premise here.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Regional" ℓ:max => TrineRegionalZeroData L R ψ B I ℓ

/-- The retained Sobolev readout has one bound for all necks, trace
planes and regional zeros. No inverse estimate occurs in the conclusion. -/
theorem TrineHeightGluingInverseFamily.exists_uniform_regionalZero_value_bound
    (hδ : 0 ≤ δ) :
    ∃ c > (0 : ℝ), ∀ (ℓ : ℝ) (C : Regional ℓ) (z : Point),
      ‖C.tube_data.tube.fullBoundedValue C.correction z‖ ≤ c * ‖C.correction‖ := by
  obtain ⟨c, hc, hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (I := I₃) (M := P) δ hδ
  refine ⟨c, hc, ?_⟩
  intro ℓ C z
  calc
    ‖C.tube_data.tube.fullBoundedValue C.correction z‖ ≤
        ‖C.tube_data.tube.fullBoundedValue C.correction‖ :=
      BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖C.tube_data.tube.fullBoundedValue‖ * ‖C.correction‖ :=
      C.tube_data.tube.fullBoundedValue.le_opNorm _
    _ ≤ c * ‖C.correction‖ :=
      mul_le_mul_of_nonneg_right (hValue _ _) (norm_nonneg _)

/-- A decaying norm bound controls both entire outer regions uniformly
over all zeros, without restricting how those zeros were constructed. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_outer_displacement
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
        dist (stripMap C.physicalMap z) (stripMap L.representative.map (z + (ℓ, 0))) < ε) ∧
      (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
        dist (stripMap C.physicalMap z) (stripMap R.representative.map (z - (ℓ, 0))) < ε) := by
  obtain ⟨η, hη, hOuter⟩ := exists_trineSpatialSplice_uniform_outer_displacement
    L.component R.component ψ B I.left_alignment I.right_alignment I.middle_data
    I.whole_data I.radius I.neighbourhood I.chart_radius hε
  obtain ⟨c, hc, hValue⟩ := I.exists_uniform_regionalZero_value_bound hδ
  have hLimit : Tendsto (fun ℓ : ℝ ↦ c * bound ℓ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hBound.const_mul c
  filter_upwards [hLimit.eventually (gt_mem_nhds hη)] with ℓ hSmall
  intro C hNorm
  exact hOuter ℓ C.tube_data C.correction C.correction_region
    (fun z ↦ ((hValue ℓ C z).trans
      (mul_le_mul_of_nonneg_left hNorm hc.le)).trans_lt hSmall)

/-- The same regional zeros converge to both original representatives
on every translated closed-strip window, uniformly over all choices. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_shifted_displacement
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ →
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ a →
        dist (stripMap C.physicalMap (z - (ℓ, 0))) (stripMap L.representative.map z) < ε ∧
        dist (stripMap C.physicalMap (z + (ℓ, 0))) (stripMap R.representative.map z) < ε := by
  filter_upwards [I.eventually_regionalZero_outer_displacement hδ hBound hε,
    eventually_ge_atTop (a + 1)] with ℓ hOuter hLength
  intro C hNorm z hz ha
  have hL : z - (ℓ, 0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz
  have hR : z + (ℓ, 0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz
  have hsL : (z - (ℓ, 0)).1 ≤ -1 := by
    change z.1 - ℓ ≤ -1
    linarith [(abs_le.1 ha).2]
  have hsR : 1 ≤ (z + (ℓ, 0)).1 := by
    change 1 ≤ z.1 + ℓ
    linarith [(abs_le.1 ha).1]
  constructor
  · simpa only [sub_add_cancel] using (hOuter C hNorm).1 _ hL hsL
  · simpa only [add_sub_cancel_right] using (hOuter C hNorm).2 _ hR hsR

/-- Closed-window convergence for any cofinal indexing filter, keeping
the supplied zeros rather than choosing a new family. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_maps
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Regional (length i)) (hNorm : ∀ i, ‖(C i).correction‖ ≤ bound (length i))
    (a : ℝ) :
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z - (length i, 0)))
      (stripMap L.representative.map) p {z : Point | z ∈ Floer.closedStrip ∧ |z.1| ≤ a} ∧
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z + (length i, 0)))
      (stripMap R.representative.map) p {z : Point | z ∈ Floer.closedStrip ∧ |z.1| ≤ a} := by
  constructor
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually
      (I.eventually_regionalZero_shifted_displacement hδ hBound hε a)] with i hi
    intro z hz
    simpa only [dist_comm] using (hi (C i) (hNorm i) z hz.1 hz.2).1
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually
      (I.eventually_regionalZero_shifted_displacement hδ hBound hε a)] with i hi
    intro z hz
    simpa only [dist_comm] using (hi (C i) (hNorm i) z hz.1 hz.2).2

/-- Compact closed-strip convergence includes both boundary edges and
uses the original translations without a subsequence. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_compact_shifted_regionalZero_maps
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Regional (length i)) (hNorm : ∀ i, ‖(C i).correction‖ ≤ bound (length i))
    {S : Set Point} (hS : IsCompact S) (hStrip : S ⊆ Floer.closedStrip) :
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z - (length i, 0)))
      (stripMap L.representative.map) p S ∧
    TendstoUniformlyOn
      (fun i z ↦ stripMap (C i).physicalMap (z + (length i, 0)))
      (stripMap R.representative.map) p S := by
  obtain ⟨a, ha⟩ := hS.bddAbove_image
    (show ContinuousOn (fun z : Point ↦ |z.1|) S from continuous_fst.abs.continuousOn)
  have hSub : S ⊆ {z : Point | z ∈ Floer.closedStrip ∧ |z.1| ≤ a} := by
    intro z hz
    exact ⟨hStrip hz, ha (mem_image_of_mem _ hz)⟩
  obtain ⟨hLeft, hRight⟩ :=
    I.tendstoUniformlyOn_shifted_regionalZero_maps hδ hBound length hLength C hNorm a
  exact ⟨hLeft.mono hSub, hRight.mono hSub⟩

/-- The correction estimate from any bounded slice inverse supplies an
admissible bound, with no comparison to the old inverse constant. -/
theorem trineRegional_exponential_bound_tendsto_zero
    (A : ℝ) {rate : ℝ} (hRate : 0 < rate) :
    Tendsto (fun ℓ : ℝ ↦ A * Real.exp (-(rate * ℓ))) atTop (𝓝 0) := by
  have hExp : Tendsto (fun ℓ : ℝ ↦ Real.exp (-(rate * ℓ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  simpa only [mul_zero] using hExp.const_mul A

end JainFirst.Pairwise.TrineAmbient
