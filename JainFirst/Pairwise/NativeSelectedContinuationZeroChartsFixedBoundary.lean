module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsTrackBootstrap

/-! Closed-edge regularity of the compact original continuation, for the
two actual fixed Lagrangian embeddings. Its original forcing can be nonzero
on an edge; the graph chart retains it exactly. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4) (hx : x ∈ S.region)
  (D : ContinuationData form) (hω : form.IsNondegenerate)
  (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
  (hCoefficients : ∀ w ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
    principal w v = S.continuationPrincipalInFrame D w v ∧
      lower w v = S.continuationZerothResidualInFrame D w v)
  (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
    (fun z v ↦ principal (z.re,z.im) v) (fun z v ↦ -lower (z.re,z.im) v)
    (fun z ↦ S.fullBoundedValue x (z.re,z.im)))

section Edge

variable {F HN N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ F HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

include hx hCoefficients hWeak in
/-- Each genuine Lagrangian track edge has a totally real graph chart
for the actual domain-varying continuation structure. -/
theorem continuation_completed_physicallySmooth_at_track_edge
    (g : ℝ × N → M) (hg : ContMDiff (𝓘(ℝ).prod IN) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod IN) (ModelWithCorners.prod Ic I) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding IN (fun p ↦ g (s,p)))
    (side : Bool) (r : ℝ)
    (hTrace : ∀ s : ℝ, ((s : ℂ), stripMap (S.map x) (stripBoundaryPoint side (s : ℂ))) ∈
      range (boundaryTrackGraph g)) :
    ContMDiffWithinAt 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip
      (r, stripBoundaryTime side) := by
  let z₀ : ℂ := (stripBoundarySign side * r : ℝ)
  obtain ⟨p, _⟩ := hTrace (stripBoundarySign side * r)
  have hj := hLag p.1
  have hdim := hj.isLagrangianMap.two_mul_finrank (hj.isImmersion.mfderiv_injective (by simp) p.2)
  obtain ⟨ψ, hp, had⟩ := exists_boundaryTrack_adaptedChart D side hω g hg hEmb hLag hdim
    (z₀, stripMap (S.map x) (stripBoundaryPoint side z₀)) (hTrace (stripBoundarySign side * r))
  exact continuation_completed_physicallySmooth_at_edge S side D hω x hx r _ hTrace ψ had hp
    (width := 1) zero_lt_one le_rfl principal lower hCoefficients hWeak

include hx hCoefficients hWeak in
/-- Each compact fixed-brane edge is an actual totally real graph chart. -/
theorem continuation_completed_physicallySmooth_at_fixed_edge
    (j : SmoothEmbedding IN I ∞ N M) (hj : hω.IsLagrangianEmbedding IN j)
    (side : Bool) (r : ℝ)
    (hTrace : ∀ s : ℝ, stripMap (S.map x) (stripBoundaryPoint side (s : ℂ)) ∈ range j) :
    ContMDiffWithinAt 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip
      (r, stripBoundaryTime side) := by
  let g : ℝ × N → M := fun q ↦ j q.2
  have hg : ContMDiff (𝓘(ℝ).prod IN) I ∞ g := j.contMDiff.comp contMDiff_snd
  let axis : SmoothEmbedding 𝓘(ℝ) Ic ∞ ℝ ℂ :=
    SmoothEmbedding.ofIsSmoothEmbedding Complex.ofRealCLM
      (Complex.ofRealCLM.isSmoothEmbedding_of_injective Complex.ofReal_injective)
  have hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod IN) (ModelWithCorners.prod Ic I) ∞ (boundaryTrackGraph g) := by
    have he : boundaryTrackGraph g = ⇑(axis.prodMap j) := by
      funext q
      simp only [boundaryTrackGraph, g, SmoothEmbedding.prodMap_apply, axis,
        SmoothEmbedding.ofIsSmoothEmbedding_apply, Complex.ofRealCLM_apply]
    rw [he]
    exact (axis.prodMap j).isSmoothEmbedding
  have hLag (s : ℝ) : hω.IsLagrangianEmbedding IN (fun p ↦ g (s,p)) := hj
  let z₀ : ℂ := (stripBoundarySign side * r : ℝ)
  have hTr (s : ℝ) : ((s : ℂ), stripMap (S.map x) (stripBoundaryPoint side (s : ℂ))) ∈
      range (boundaryTrackGraph g) := by
    obtain ⟨p, hp⟩ := hTrace s
    exact ⟨(s,p), Prod.ext rfl hp⟩
  obtain ⟨p, _⟩ := hTrace (stripBoundarySign side * r)
  have hdim := hj.isLagrangianMap.two_mul_finrank (hj.isImmersion.mfderiv_injective (by simp) p)
  obtain ⟨ψ, hp, had⟩ := exists_boundaryTrack_adaptedChart D side hω g hg hEmb hLag hdim
    (z₀, stripMap (S.map x) (stripBoundaryPoint side z₀)) (hTr (stripBoundarySign side * r))
  exact continuation_completed_physicallySmooth_at_edge S side D hω x hx r _ hTr ψ had hp
    (width := 1) zero_lt_one le_rfl principal lower hCoefficients hWeak

end Edge

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

include hx hCoefficients hWeak in
/-- The actual weighted compact continuation zero is physically smooth both
on the interior and at both full original Lagrangian sides. -/
theorem fixedContinuation_physicalSmooth_closedStrip
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hSides : ∀ s, S.map x (stripParameter s, chordStart) ∈ range j₀ ∧
      S.map x (stripParameter s, chordFinish) ∈ range j₁)
    (hInterior : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
  have hLower (s : ℝ) :
      stripMap (S.map x) (stripBoundaryPoint false (s : ℂ)) ∈ range j₀ := by
    rw [stripBoundaryPoint_ofReal]
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    change S.map x (stripParameter (1 * s), chordParameter 0) ∈ _
    rw [one_mul, h₀]
    exact (hSides s).1
  have hUpper (s : ℝ) :
      stripMap (S.map x) (stripBoundaryPoint true (s : ℂ)) ∈ range j₁ := by
    rw [stripBoundaryPoint_ofReal]
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change S.map x (stripParameter ((-1) * s), chordParameter 1) ∈ _
    rw [h₁]
    exact (hSides ((-1) * s)).2
  intro w hw
  rcases w with ⟨s,t⟩
  change 0 ≤ t ∧ t ≤ 1 at hw
  rcases eq_or_lt_of_le hw.1 with h0 | h0
  · subst t
    exact continuation_completed_physicallySmooth_at_fixed_edge S x hx D hω principal lower
      hCoefficients hWeak j₀ hj₀ false s hLower
  rcases eq_or_lt_of_le hw.2 with h1 | h1
  · subst t
    exact continuation_completed_physicallySmooth_at_fixed_edge S x hx D hω principal lower
      hCoefficients hWeak j₁ hj₁ true s hUpper
  have hi : (s,t) ∈ Floer.openStrip := ⟨h0,h1⟩
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  exact ((hInterior (s,t) hi).contMDiffAt (ho.mem_nhds hi)).contMDiffWithinAt

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
