module

public import JainFirst.LagrangianBoundaryEnergy
public import JainFirst.StripBubble4Area
import all JainFirst.StripBubble4BoundaryJets

/-!
# Source-dependent boundary equation and area in one target chart

The almost complex structure is evaluated at the actual source point.
The same within-derivative chain rule transports its equation and the
literal symplectic area density, including the closed real boundary.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Area transport is pointwise and does not require the target structure
to be independent of the source. It uses the original within-derivatives. -/
theorem boundaryChartForm_areaDensityWithinAt
    (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℂ → M} {S : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z)
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S z) (huψ : u z ∈ ψ.source) :
    boundaryAreaDensity form u S z = boundaryChartForm form ψ (ψ (u z))
      ![fderivWithin ℝ (ψ ∘ u) S z 1, fderivWithin ℝ (ψ ∘ u) S z Complex.I] := by
  have hcomp := mfderivWithin_comp (u := univ) z
    (ψ.mdifferentiableAt (by simp) huψ).mdifferentiableWithinAt hu
    (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hcomp
  have hd (v : ℂ) : fderivWithin ℝ (ψ ∘ u) S z v =
      mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z v) :=
    DFunLike.congr_fun hcomp (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  rw [hd 1, hd Complex.I, boundaryChartForm_apply_mfderiv form ψ huψ]
  rfl

/-- A source-dependent smooth target structure transports through the
same chart as the symplectic area. No constancy in the source is assumed. -/
theorem sourceDependent_lagrangianBoundaryChart_transport
    (form : SmoothTwoForm I M) (J : ℂ → SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S)
    (huψ : MapsTo u S ψ.source)
    (hCR : ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J z (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    ContDiffOn ℝ 3 (ψ ∘ u) S ∧ ∀ z ∈ S,
      fderivWithin ℝ (ψ ∘ u) S z Complex.I =
        (J z).chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
          (fderivWithin ℝ (ψ ∘ u) S z 1) ∧
      boundaryAreaDensity form u S z =
        boundaryChartForm form ψ (ψ (u z))
          ![fderivWithin ℝ (ψ ∘ u) S z 1, fderivWithin ℝ (ψ ∘ u) S z Complex.I] := by
  refine ⟨contMDiffOn_iff_contDiffOn.mp
    ((ψ.contMDiffOn.of_le (by simp)).comp hu huψ), fun z hz ↦ ?_⟩
  have hdu := hu.mdifferentiableOn (by norm_num) z hz
  exact ⟨HigherConvergence.chart_cauchyRiemannWithinAt ψ (J z) (hS z hz) hdu
    (huψ hz) (hCR z hz), boundaryChartForm_areaDensityWithinAt form ψ (hS z hz) hdu
      (huψ hz)⟩

/-- Restriction to an open source window preserves the literal closed
half-plane derivatives in both the equation and area identity. -/
theorem sourceDependent_lagrangianBoundaryChart_halfPlane_transport
    (form : SmoothTwoForm I M) (J : ℂ → SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℂ → M} {O : Set ℂ}
    (hO : IsOpen O) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ O))
    (huψ : MapsTo u (boundaryHalfPlane ∩ O) ψ.source)
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ O,
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J z (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) :
    ContDiffOn ℝ 3 (ψ ∘ u) (boundaryHalfPlane ∩ O) ∧ ∀ z ∈ boundaryHalfPlane ∩ O,
      fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z Complex.I =
        (J z).chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
          (fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z 1) ∧
      boundaryAreaDensity form u boundaryHalfPlane z =
        boundaryChartForm form ψ (ψ (u z))
          ![fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z 1,
            fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z Complex.I] := by
  obtain ⟨hsm, htrans⟩ := sourceDependent_lagrangianBoundaryChart_transport form J ψ
    (S := boundaryHalfPlane ∩ O) ((uniqueDiffOn_setOfPred_le_im 0).inter hO) hu huψ (fun z hz ↦ by
      simpa only [mfderivWithin_inter (hO.mem_nhds hz.2)] using hCR z hz)
  refine ⟨hsm, fun z hz ↦ ?_⟩
  simpa only [boundaryAreaDensity, mfderivWithin_inter (hO.mem_nhds hz.2),
    fderivWithin_inter (hO.mem_nhds hz.2)] using htrans z hz

end JainFirst
