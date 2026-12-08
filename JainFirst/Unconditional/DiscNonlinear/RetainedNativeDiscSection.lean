module

public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.NativeInterface.V2.Strips

/-!
# Literal fixed-scale carrier for a completed original disc face

This is the native unscaled representation: source frame `(∂s, ∂t)`,
ordinary restricted strip volume in source and target, and the original
exponential end weight in the source jets and target section. It records one
actual tube and map rather than existentially changing coordinates whenever
a consumer is invoked. It is not a claim of scale-uniform charts, norms, or
inverse bounds. A different measured representation requires actual
transport from this same chart.
-/

@[expose] public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 45000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}

variable (A : StripData form) (x : HamiltonianChord A L₀ L₁)
  (lower upper : BraneData I M) (centre : C(Sq, M)) (δ : ℝ)

/-- One actual completed section at one positive gluing scale, with the
unchanged original Hamiltonian, tube, measure, jets, and derivative. -/
structure RetainedNativeDiscSection where
  chart : StripSectionChart A x x 4 δ
  tube : SpatialStripTube I (M := M) δ chart.planes
  region_eq : tube.region = chart.region
  core_eq : tube.core = chart.core
  map_eq : tube.map = chart.map
  frame_eq : ∀ b z (v : E), tube.frame b z v = chart.frame b z v
  zero_core : 0 ∈ chart.core
  centre_eq : chart.map 0 = centre
  ends : ∀ b t, chart.map b (chordStart, t) = x.val t ∧
    chart.map b (chordFinish, t) = x.val t
  original_boundary : ∀ b ∈ chart.region, ∀ (side : Bool) (s : ℝ),
    stripMap (chart.map b) (s, if side then 1 else 0) ∈
      (if side then upper else lower).support
  realized : chart.SectionRealized A x x lower upper
  weak_section : ∀ b ∈ chart.region,
    (chart.sectionMap b : Point → E) =ᵐ[μ] fun z ↦
      (b.val z).2.1 +
      tube.pairPrincipalInFrame A z (tube.fullBoundedValue b z) (b.val z).2.2 +
        Real.exp (δ * |z.1|) • tube.pairZerothResidualInFrame A z (tube.fullBoundedValue b z)
  linearization : StripW1p δ chart.planes 4 →L[ℝ] StripLp (E := E) 4
  linearization_eq : HasFDerivAt chart.sectionMap linearization 0

end JainFirst.Unconditional.DiscNonlinear
