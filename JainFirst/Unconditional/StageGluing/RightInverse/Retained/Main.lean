module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Assembly
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Main
public import JainFirst.Unconditional.StageGluing.Frames.Main

/-!
# The uniform right inverse on the retained framed family (action `uniform-right-inverse--proper-stage`)

`retainedUniformRightInverse : RetainedUniformRightInverse G φ`: for every member `P` of the class of
ordinary stage families and every weight `δ` of `P` at which the retained completed sections of all
strips of all stages `s ≠ ∅` have onto linearization (`AllStripsRegular`, node `mixed-regularity`),
every stage `s ≠ ∅` and every matching broken pair `(u, v)` of `P(s)` there is `M > 0`, fixed before
the neck length, such that for all sufficiently large `R` the derivative at the centre of the
restored completed equation of the retained uniformly framed restored preglue
`(retainedFrames G φ hw u v).restored R` has a right inverse of norm at most `M`.

`retainedInverse_and_estimate` puts it together with the nonlinear remainder estimate on the same
restored preglue: the bound of the inverse, the source radius and the constant of the estimate are
fixed before the neck length. This is what the Newton step of the correction takes, besides the
error bound.

Packages: exterior models on the retained transports and their right inverses (`Exterior/`), the
exterior comparison (`Comparison/`), the zeroth readback with the residual kept (`Readback/`), the
middle comparison (`Middle/`); assembly `Assembly.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames
  retainedFrames_remainderEstimate)
open JainFirst.Unconditional.StageGluing.Nonlinear (RemainderEstimateAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Action `uniform-right-inverse--proper-stage`.** The uniform right inverse of the splice
derivative on the retained uniformly framed family, at every stage `s ≠ ∅` of a member whose retained
sections are regular. -/
theorem retainedUniformRightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse_of_readback G φ (exteriorModelsExist G φ)
    (exteriorModelInverses G φ) (exteriorComparison G φ) (zerothReadbackWithResidual G φ)
    (middleComparison_of_readback G φ)

/-- **The inverse and the nonlinear estimate on one restored preglue.** For a regular member, a
stage `s ≠ ∅` and a matching broken pair: a bound `M` of the right inverse, a source radius `ρ` and a
constant `K` of the remainder estimate, all fixed before the neck length, such that for all
sufficiently large `R` the retained restored preglue at `R` has a right inverse of its splice
derivative of norm at most `M` and satisfies the remainder estimate on the ball of radius `ρ` with
constant `K`. -/
theorem retainedInverse_and_estimate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : AllStripsRegular G φ P hw)
    (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∃ M > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
        HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M ∧
          RemainderEstimateAt G φ ((retainedFrames G φ hw u v).restored R hR) ρ K := by
  obtain ⟨M, hM, hInverse⟩ :=
    retainedUniformRightInverse G φ P hw hRegular s hs input middle output u v
  obtain ⟨ρ, hρ, K, hK, hEstimate⟩ := retainedFrames_remainderEstimate G φ hw u v
  refine ⟨M, hM, ρ, hρ, K, hK, ?_⟩
  filter_upwards [hInverse] with R hR' hR
  exact ⟨hR' hR, hEstimate R hR⟩

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
