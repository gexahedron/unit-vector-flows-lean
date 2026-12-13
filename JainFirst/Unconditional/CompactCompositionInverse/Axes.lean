module

public import JainFirst.Unconditional.CompactCompositionInverse.Stationary
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTangents
public import JainFirst.Floer.V4.PairExistence.ChordFlowFamily
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.PaperFaithful.Pearl2.OrdinarySmoothStructurePath
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Express the selected chord chart in the native fibre. Transport the entire complex structure path. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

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
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice
open JainFirst.Native.Slice.Block

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem linear_image (χ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (e : V ≃L[ℝ] E) (Q : Submodule ℝ V) (L : Set M)
    (h : χ.toOpenPartialHomeomorph.IsImage L Q) :
    (chartInModel χ e).toOpenPartialHomeomorph.IsImage L (Q.comap e.symm.toLinearEquiv.toLinearMap) := by
  intro x hx
  change x ∈ (chartInModel χ e).source at hx
  rw [chartInModel_source] at hx
  change e.symm (chartInModel χ e x) ∈ Q ↔ x ∈ L
  rw [chartInModel_apply,e.symm_apply_apply]
  exact h hx

structure MiddleChart (P : StripData form) {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁) where
  chart : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞
  centre : g.val chordStart ∈ chart.source
  origin : chart (g.val chordStart) = 0
  low : Submodule ℝ E
  high : Submodule ℝ E
  lower : chart.toOpenPartialHomeomorph.IsImage L₀ low
  upper : chart.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) high

variable {g : HamiltonianChord P L₀ L₁}

def in_model (C : ChordFlowCoordinates P L₀ L₁ g.val V)
    (h : C.flow 1 = chordFlow P 0 1) : MiddleChart P g :=
  let e : V ≃L[ℝ] E := (partialChartFrame C.chart (g.val chordStart) C.center_mem).symm
  ⟨chartInModel C.chart e,
    (chartInModelAt_center C.chart _ C.center_mem C.center_zero).1,
    (chartInModelAt_center C.chart _ C.center_mem C.center_zero).2,
    C.lowerPlane.comap e.symm.toLinearEquiv.toLinearMap,
    C.upperPlane.comap e.symm.toLinearEquiv.toLinearMap,
    linear_image C.chart e _ _ C.lower_image,
    linear_image C.chart e _ _ (by rw [← h]; exact C.upper_image)⟩

namespace MiddleChart

variable (N : MiddleChart P g) (hω : form.IsNondegenerate)

theorem at_zero : (0 : E) ∈ N.chart.target :=
  N.origin ▸ N.chart.map_source N.centre

theorem origin_inv : N.chart.symm 0 = g.val chordStart := by
  rw [← N.origin]
  exact N.chart.toPartialEquiv.left_inv N.centre

def field (q : ℝ × E) : Endo :=
  ((chordFlowPulledFamily P hω).freezeSmooth q.1).chartPushforward
    N.chart.toOpenPartialHomeomorph q.2

theorem field_smooth : ContDiffOn ℝ ∞ (N.field hω) (univ ×ˢ N.chart.target) :=
  contDiffOn_chartPushforward_frozen_path (chordFlowPulledFamily P hω) N.chart

theorem stationary_smooth : ContDiffOn ℝ ∞ (fun t ↦ N.field hω (t,0)) Width :=
  (N.field_smooth hω).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ ↦ ⟨mem_univ _,N.at_zero⟩)

theorem field_eq (t : ℝ) (x : M) (hx : x ∈ N.chart.source) (v : TangentSpace I x) :
    N.field hω (t,N.chart x) (partialChartFrame N.chart x hx v) =
      partialChartFrame N.chart x hx (chordFlowPulledStructure P hω x t v) := by
  let A := (chordFlowPulledFamily P hω).freezeSmooth t
  have he : A.toEndomorphism x v = chordFlowPulledStructure P hω x t v := by
    unfold A
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact chordFlowPulledFamily_apply P hω t x v
  rw [← he]
  exact (partialChartFrame_structure A N.chart hx v).symm

def basis : E ≃L[ℝ] TangentSpace I (g.val chordStart) :=
  (partialChartFrame N.chart _ N.centre).symm

theorem stationary_eq (t : ℝ) (v : E) :
    N.field hω (t,0) v = compactEndNormalizedACS P hω (g.val chordStart) N.basis t v := by
  have h := N.field_eq hω t _ N.centre (N.basis v)
  rw [N.origin] at h
  have hv : partialChartFrame N.chart _ N.centre (N.basis v) = v :=
    (partialChartFrame N.chart _ N.centre).apply_symm_apply v
  rw [hv] at h
  exact h

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
