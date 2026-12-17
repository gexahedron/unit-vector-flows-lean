module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.Main
public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.Main

/-!
# The selected-stage nonlinear remainder estimate (action `nonlinear-estimates--proper-stage`)

`framedRemainderEstimate : FramedRemainderEstimate G φ`: for every member `P` of the class of
ordinary stage families, its weight `δ`, every stage `s` (the base stage included), every axes `a`
and frame bounds `Λ` and `r₀ > 0` there are a source radius `ρ > 0` and a constant `K ≥ 0` such that
the literal restored completed equation of every restored preglue of every matching broken pair of
`P(s)`, at every neck length, whose retained frame data are bounded by `(a, Λ, r₀)`, satisfies the
quadratic remainder estimate of the Newton step on the ball of radius `ρ`, with the actual
derivative at the centre.

Two consequences are recorded:

* `exists_remainderEstimateAt`: every restored preglue satisfies the estimate with constants
  depending on its own frame bounds (the class is not empty: each restored preglue is framed by
  its own axes, tube radius and background norm). Uniformity in the neck length is exactly the
  uniformity of these three bounds.
* `nonlinearEstimatesProperStage_of_framedExists`: with restored preglues whose frame bounds are
  fixed before the neck parameter (`FramedRestoredPreglueExists`, proved in `StageGluing/Frames/Main.lean`; a separate
  construction shared with the uniform right inverse), the estimate holds in the order of choices
  of the consumer.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Nonlinear

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Action `nonlinear-estimates--proper-stage`.** The nonlinear remainder estimate for every
uniformly framed restored preglue, with constants chosen from the member, the weight, the stage and
the frame bounds alone. -/
theorem framedRemainderEstimate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : FramedRemainderEstimate G φ :=
  framedRemainderEstimate_of_fibreLipschitz G φ (framedFibreLipschitz G φ)

/-- Every restored preglue is framed by its own auxiliary axes, the norm of its retained background
and its retained tube radius. -/
theorem uniformlyFramed_self {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    UniformlyFramed G φ B.auxiliaryAxes ‖B.coefficientSection.background‖
      B.coefficientSection.tube.radius B :=
  ⟨rfl, le_rfl, fun z _ ↦ B.coefficientSection.background.norm_coe_le_norm z⟩

/-- **Every restored preglue has the estimate**, on a ball and with a constant determined by its
own frame bounds. In particular the restored preglues that carry the proved error bound
(`exists_allStage_restoredPreglue_error`) do; what they lack is a bound on these constants that is
uniform in the neck length. -/
theorem exists_remainderEstimateAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ), RemainderEstimateAt G φ B ρ K := by
  obtain ⟨ρ, hρ, K, hK, hClass⟩ := framedRemainderEstimate G φ P hw s B.auxiliaryAxes
    ‖B.coefficientSection.background‖ B.coefficientSection.tube.radius
    B.coefficientSection.tube.radius_pos
  exact ⟨ρ, hρ, K, hK, hClass input middle output u v R B (uniformlyFramed_self G φ B)⟩

/-- With framed restored preglues for all large necks, the estimate holds in the order of choices
of the consumer: frame bounds, radius and constant before the neck parameter. -/
theorem nonlinearEstimatesProperStage_of_framedExists {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hExists : FramedRestoredPreglueExists G φ) : NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage_of_packages G φ hExists (framedRemainderEstimate G φ)

end JainFirst.Unconditional.StageGluing.Nonlinear
