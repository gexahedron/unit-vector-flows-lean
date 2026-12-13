module

public import JainFirst.Unconditional.CompactCompositionInverse.Axes
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHEndAttachment
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Straighten both traces in the chart used by the moving preglue. The target need not be compact. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

open JainFirst.Unconditional.CompactCompositionInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice
open JainFirst.Native.Slice.Block

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem plane_image (χ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (e : V ≃L[ℝ] E) (Q : Submodule ℝ V) (L : Set M)
    (h : χ.toOpenPartialHomeomorph.IsImage L Q) :
    (chartInModel χ e).toOpenPartialHomeomorph.IsImage L (Q.comap e.symm.toLinearEquiv.toLinearMap) := by
  intro x hx
  change x ∈ (chartInModel χ e).source at hx
  rw [chartInModel_source] at hx
  change e.symm (chartInModel χ e x) ∈ Q ↔ x ∈ L
  rw [chartInModel_apply,e.symm_apply_apply]
  exact h hx

structure NeckChart (P : StripData form) {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁) where
  chart : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞
  centre : g.val chordStart ∈ chart.source
  origin : chart (g.val chordStart) = 0
  low : Submodule ℝ E
  high : Submodule ℝ E
  lower : chart.toOpenPartialHomeomorph.IsImage L₀ low
  upper : chart.toOpenPartialHomeomorph.IsImage L₁ high

variable {g : HamiltonianChord P L₀ L₁}

def reframe (χ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (Q₀ Q₁ : Submodule ℝ V) (hc : g.val chordStart ∈ χ.source) (ho : χ (g.val chordStart) = 0)
    (hl : χ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hh : χ.toOpenPartialHomeomorph.IsImage L₁ Q₁) : NeckChart P g :=
  let e : V ≃L[ℝ] E := (partialChartFrame χ (g.val chordStart) hc).symm
  ⟨chartInModel χ e, (chartInModelAt_center χ _ hc ho).1, (chartInModelAt_center χ _ hc ho).2,
    Q₀.comap e.symm.toLinearEquiv.toLinearMap, Q₁.comap e.symm.toLinearEquiv.toLinearMap,
    plane_image χ e _ _ hl, plane_image χ e _ _ hh⟩

namespace NeckChart

variable (N : NeckChart P g)

def planes (side : Bool) (_ : ℝ) : Submodule ℝ E := if side = true then N.high else N.low

theorem at_zero : (0 : E) ∈ N.chart.target :=
  N.origin ▸ N.chart.map_source N.centre

theorem origin_inv : N.chart.symm 0 = g.val chordStart := by
  rw [← N.origin]
  exact N.chart.toPartialEquiv.left_inv N.centre

def field (q : ℝ × E) : Endo :=
  (P.complexStructure.freezeSmooth q.1).chartPushforward N.chart.toOpenPartialHomeomorph q.2

theorem field_smooth : ContDiffOn ℝ ∞ N.field (univ ×ˢ N.chart.target) :=
  contDiffOn_chartPushforward_frozen_path P.complexStructure N.chart

theorem stationary_smooth : ContDiffOn ℝ ∞ (fun t ↦ N.field (t,0)) Width :=
  N.field_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ ↦ ⟨mem_univ _,N.at_zero⟩)

theorem field_eq (t : ℝ) (x : M) (hx : x ∈ N.chart.source) (v : TangentSpace I x) :
    N.field (t,N.chart x) (partialChartFrame N.chart x hx v) =
      partialChartFrame N.chart x hx (P.complexStructure.tangentEndomorphism (t,x) v) := by
  have he := (partialChartFrame_structure (P.complexStructure.freezeSmooth t) N.chart hx v).symm
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism] at he
  exact he

def basis : E ≃L[ℝ] TangentSpace I (g.val chordStart) :=
  (partialChartFrame N.chart _ N.centre).symm

theorem stationary_eq (t : ℝ) (v : E) :
    N.field (t,0) v = zeroHEndNormalizedACS P (g.val chordStart) N.basis t v := by
  have h := N.field_eq t _ N.centre (N.basis v)
  rw [N.origin] at h
  have hv : partialChartFrame N.chart _ N.centre (N.basis v) = v :=
    (partialChartFrame N.chart _ N.centre).apply_symm_apply v
  rw [hv] at h
  exact h

end NeckChart

end JainFirst.Unconditional.MovingCompositionInverse
