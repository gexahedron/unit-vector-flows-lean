module

public import JainFirst.Unconditional.TrineCollarSobolev.ClosedFrame
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Unconditional.StageCollarSobolev.UnaryTargetOfStrip
import all JainFirst.Floer.UnaryStripPerturbations

/-! Move the smooth inverse-frame field in the original displaced tube
to the actual unary polygon using its genuine chart and inverse. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.V4 Floer.UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Analysis
open Bundle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem spatialDisplaced_unary_frame_symm_smooth
    (T : SpatialStripTube I (M := M) δ planes) {u : StripW1p δ planes 4}
    (hu : u ∈ T.region)
    (hx : ContDiffOn ℝ ∞ (T.fullBoundedValue u : (ℝ × ℝ) → E) closedStrip)
    (d : PolygonDomain 1) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ d.surface) :
    ContMDiffOn 𝓘(ℝ,ℂ) (I.prod 𝓘(ℝ,E)) ∞
      (fun z ↦ TotalSpace.mk' E (stripMap (T.map u) (unaryStripCoordinate d z))
        ((T.frame u (unaryStripCoordinate d z)).symm (ξ z))) d.surface := by
  let η := ξ ∘ unaryFullStripChart d
  have hη : ContDiffOn ℝ ∞ η closedStrip :=
    hξ.comp (unaryFullStripChart_contDiffOn d) (unaryFullStripChart_bijOn d).mapsTo
  have hT := JainFirst.Unconditional.TrineCollarSobolev.spatial_original_inverse_frame_smooth T hu hx η hη
  have hread : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) ∞ (unaryStripCoordinate d) d.surface :=
    fun _ hz ↦ (unaryStripCoordinate_contDiffAt d hz).contMDiffAt.contMDiffWithinAt
  have hh := hT.comp hread (fun _ hz ↦ unaryStripCoordinate_mem d hz)
  refine hh.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, η, unaryStripChart_coordinate d hz]

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.spatialDisplaced_unary_frame_symm_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.spatialDisplaced_unary_frame_symm_smooth
