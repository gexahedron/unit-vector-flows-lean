module

public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
public import JainFirst.StripGluingNewton

/-!
# Selected-stage nonlinear remainder: statements

Blueprint action `nonlinear-estimates--proper-stage` ("Bound the selected-stage nonlinear
remainder"), recorded as `FramedRemainderEstimate` below and proved in `Main.lean`
(`framedRemainderEstimate`): the quadratic remainder estimate of the Newton step for the literal
restored completed equation of every restored preglue with bounded frame data. The record before
5 Dec 2026 read "the original selected-stage completed equation satisfies the uniform nonlinear
remainder estimate on its chosen source ball", with assumptions: the actual selected datum `P`, the
original positive weight, the broken-pair preglue, uniform bounds chosen before the neck parameter.
Consumer: `strip-gluing--stage-completed-correction`, whose Newton step is
`JainFirst.StripGluing.exists_unique_zero_in_slice` (`JainFirst/StripGluingNewton.lean`): it takes
exactly the quadratic difference estimate `QuadraticRemainderOn f D r C` on a closed ball, for the
same operator `D` that the right inverse inverts.

## The objects

* The equation is the literal restored completed equation of the literal preglue,
  `B.nativeChart.sectionMap` for `B : RestoredPreglue G φ P u v R δ`
  (`JainFirst/Pairwise/OrdinaryStagePreglueEquation.lean`): same `P`, same weight `δ`, same broken
  pair `(u, v)`, centre `B.map` = the literal preglue (`OriginalConstruction`), offset = the weighted
  physical residual. Its source `StripW1p δ B.nativeChart.planes 4` **depends on `R` and on the
  retained transport** (the moving trace planes are those of the straightened preglue in the frame
  `B.transport`); the target `StripLp 4` is fixed.
* The derivative is `fderiv ℝ B.nativeChart.sectionMap 0`; by `CoefficientSection.equation_hasFDerivAt_zero`
  it is the actual spatial linearization (`SpatialStripTube.spatialLinearization`). The remainder of
  the offset equation equals that of the unrestored section, so the estimate does not involve the
  offset.

## Why a frame class is needed (main finding of the survey)

A `RestoredPreglue` retains a transport `T` and a coefficient section (tube, domain, background).
The generic estimate `SpatialStripTube.norm_spatialRemainder_sub_le`
(`Floer/V4/PairExistence/SpatialStripQuadratic.lean`) gives the constant `2 K C` from (i) a ball
`closedBall 0 r ⊆ tube.region`, (ii) `‖tube.fullBoundedValue‖ ≤ C` (uniform in everything:
`exists_uniform_spatialStripTube_value_norm`), (iii) fibre Lipschitz constants `K` of the principal
coefficient and of the Hadamard factor of the zeroth coefficient along the background. The zeroth
coefficient is affine in the first derivatives of the frame matrices and of the straightened preglue
(`mixedStageCompatibleCoreSpatialZerothResidual`), so `K` depends on `‖∂T‖`, and (i) needs a lower
bound for the tube radius. The only constructed `RestoredPreglue`s (`exists_allStage_restoredPreglue_error`)
choose `T` by the compact subdivision construction `exists_stripProductTransport_certified` and the
radius by the generalized tube lemma, separately for each `R`: no bound uniform in `R` is retained
or derivable. A statement for *every* `RestoredPreglue` is not true (the tube radius is arbitrary;
`NonlinearEstimateEveryRestored` below records the shape, not the action).

Hence the action is the estimate for every restored preglue of the **same retained type** whose
frame data are bounded (`UniformlyFramed`): fixed auxiliary axes, tube radius `≥ r₀`, true jet
background bounded by `Λ` on the closed strip. The existence of such restored preglues with bounds
fixed before the neck parameter is the separate action `strip-gluing--stage-uniform-frames`
(`FramedRestoredPreglueExists`, proved in `StageGluing/Frames/Main.lean`). The uniform right inverse is stated for the retained
family of that action, so that the consumer applies the inverse and the estimate to one `B`.

## Statements

* `FramedRemainderEstimate`: the action `nonlinear-estimates--proper-stage` — the estimate for every
  framed restored preglue, with constants depending only on `(P, δ, s, a, Λ, r₀)`, uniform in the
  chords, the pair and `R`.
* `FramedRestoredPreglueExists`: the action `strip-gluing--stage-uniform-frames` (a construction
  shared with the uniform right inverse; proved in `StageGluing/Frames/Main.lean`) — framed restored preglues exist
  for all large `R`.
* `NonlinearEstimatesProperStage`: the composite with the frame action, in the consumer's order of
  choices.
* Package statements `FramedFibreLipschitz` (N1a/N1b), `UniformPreglueJets` (N0a/N0b),
  `UniformFramedCoefficientSections` (N0c).
* Compiled assemblies at the end of this file.

The stage `s` is arbitrary, including the base stage `∅` (whose preglue and error are proved by
`strip-gluing--stage-preglue` and `preglue-error--proper-stage`); the estimate uses no regularity
and no right inverse. See `research/agents/stage_gluing/nl/PLAN.md`.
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

/-! ## Generic shape taken by the Newton step -/

/-- The quadratic difference estimate of `JainFirst.StripGluing.exists_unique_zero_in_slice`
(hypothesis `hquadratic`) on the closed ball of radius `ρ`, with constant `K`. -/
def QuadraticRemainderOn {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (Df : X →L[ℝ] Y) (ρ K : ℝ) : Prop :=
  ∀ x ∈ closedBall (0 : X) ρ, ∀ y ∈ closedBall (0 : X) ρ,
    ‖JainFirst.StripGluing.remainder f Df x - JainFirst.StripGluing.remainder f Df y‖ ≤
      K * (‖x‖ + ‖y‖) * ‖x - y‖

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-! ## The estimate at one restored preglue, and the frame class -/

/-- The nonlinear remainder estimate of the literal restored equation of `B` on the source ball of
radius `ρ`: the ball lies in the actual coordinate region of the retained tube, and the remainder
relative to the actual derivative at the centre satisfies the quadratic difference estimate with
constant `K`. -/
def RemainderEstimateAt {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (ρ K : ℝ) : Prop :=
  closedBall (0 : StripW1p δ B.nativeChart.planes 4) ρ ⊆ B.nativeChart.region ∧
    QuadraticRemainderOn B.nativeChart.sectionMap (fderiv ℝ B.nativeChart.sectionMap 0) ρ K

/-- Uniform control of the retained frame data of a restored preglue: auxiliary axes `a`, retained
tube radius at least `r₀`, and the retained true jet background (time, straightened position,
frame matrices, and their two first strip derivatives) bounded by `Λ` on the closed strip. Every
field is retained data of `B`; nothing about the equation is assumed. -/
def UniformlyFramed {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (a : Dart E → Vec3) (Λ r₀ : ℝ) (B : RestoredPreglue G φ P u v R δ) : Prop :=
  B.auxiliaryAxes = a ∧ r₀ ≤ B.coefficientSection.tube.radius ∧
    ∀ z ∈ Floer.closedStrip, ‖B.coefficientSection.background z‖ ≤ Λ

/-! ## The composite in the consumer's order of choices -/

/-- **Composite of `nonlinear-estimates--proper-stage` with `strip-gluing--stage-uniform-frames`**,
in the consumer's order of choices; it follows from `FramedRestoredPreglueExists` (the action
`strip-gluing--stage-uniform-frames`) by `nonlinearEstimatesProperStage_of_framedExists`
(`Main.lean`). For the selected member `P` and its original
positive weight `δ` (`StageWeight`, node `mixed-regularity--selected-weight`), every stage `s`
(the base stage included), every chord triple and every matching broken pair `(u, v)`: there are
axes `a`, frame bounds `Λ, r₀`, a source radius `ρ` and a constant `K`, all chosen before the neck
parameter, such that restored preglues of the pair with frame bounds `(a, Λ, r₀)` exist for all
sufficiently large `R`, and the literal restored equation of every such restored preglue satisfies
the quadratic remainder estimate on the ball of radius `ρ` with constant `K`.

The second clause is universal over the class, so the consumer can apply it to the restored
preglue on which the uniform right inverse is proved, provided that action is stated for the same
class (see `PLAN.md`). The error bound of `preglue-error--proper-stage` transfers to any restored
preglue of the same pair and neck (its norm is the weighted residual norm of the common centre). -/
def NonlinearEstimatesProperStage : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ (a : Dart E → Vec3) (Λ r₀ ρ K : ℝ), 0 < r₀ ∧ 0 < ρ ∧ 0 ≤ K ∧
        (∀ᶠ R : ℝ in atTop, ∃ B : RestoredPreglue G φ P u v R δ,
          UniformlyFramed G φ a Λ r₀ B) ∧
        ∀ (R : ℝ) (B : RestoredPreglue G φ P u v R δ),
          UniformlyFramed G φ a Λ r₀ B → RemainderEstimateAt G φ B ρ K

/-! ## The action: the estimate on the frame class -/

/-- **Action `nonlinear-estimates--proper-stage`.** For every stage, axes `a` and frame
bounds `Λ, r₀ > 0` there are `ρ > 0` and `K ≥ 0` such that the literal restored equation of
*every* restored preglue (any chord triple, any broken pair, any neck `R`) with frame bounds
`(a, Λ, r₀)` satisfies the quadratic remainder estimate on the ball of radius `ρ`. -/
def FramedRemainderEstimate : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (a : Dart E → Vec3) (Λ r₀ : ℝ), 0 < r₀ →
      ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
        ∀ (input middle output : mixedStageChord G (P.data s) s)
          (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
          (R : ℝ) (B : RestoredPreglue G φ P u v R δ),
          UniformlyFramed G φ a Λ r₀ B → RemainderEstimateAt G φ B ρ K

/-- **N1a/N1b output.** Uniform fibre Lipschitz bounds of the two actual coefficient maps of every
framed restored preglue along its retained background, on a fibre ball of radius `r ≤ r₀` chosen
from `(P, s, a, Λ, r₀)` alone. This is hypothesis (iii) of the generic estimate, on a sub-ball of the
tube ball (the generic lemma must be restated with Lipschitz bounds only on the ball reached by
`closedBall 0 ρ`; package N1c). -/
def FramedFibreLipschitz : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (a : Dart E → Vec3) (Λ r₀ : ℝ), 0 < r₀ →
      ∃ r > (0 : ℝ), r ≤ r₀ ∧ ∃ K ≥ (0 : ℝ),
        ∀ (input middle output : mixedStageChord G (P.data s) s)
          (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
          (R : ℝ) (B : RestoredPreglue G φ P u v R δ),
          UniformlyFramed G φ a Λ r₀ B →
          ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
            ∀ y ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
            ‖mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
                (FullPhysicalPreglue.core G (B.construction.physical G φ P))
                (P.data s).complexStructure (B.coefficientSection.background z, x) -
              mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
                (FullPhysicalPreglue.core G (B.construction.physical G φ P))
                (P.data s).complexStructure (B.coefficientSection.background z, y)‖ ≤
              K * ‖x - y‖ ∧
            ‖fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ
                B.auxiliaryAxes (FullPhysicalPreglue.core G (B.construction.physical G φ P))
                (P.data s).complexStructure) (B.coefficientSection.background z, x) -
              fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ
                B.auxiliaryAxes (FullPhysicalPreglue.core G (B.construction.physical G φ P))
                (P.data s).complexStructure) (B.coefficientSection.background z, y)‖ ≤
              K * ‖x - y‖

/-! ## The action strip-gluing--stage-uniform-frames: existence of framed restored preglues -/

/-- **Action `strip-gluing--stage-uniform-frames`** (proved as `Frames.framedRestoredPreglueExists`,
`StageGluing/Frames/Main.lean`). For every stage, chord triple and broken pair there are axes `a` and
frame bounds `Λ, r₀ > 0` such that restored preglues with these frame bounds exist for all large `R`.
The construction (a spliced rotation transport along the preglue family with uniformly bounded first
derivatives, and a uniform tube) is in `StageGluing/Frames/`. -/
def FramedRestoredPreglueExists : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ (a : Dart E → Vec3) (Λ r₀ : ℝ), 0 < r₀ ∧
        ∀ᶠ R : ℝ in atTop, ∃ B : RestoredPreglue G φ P u v R δ, UniformlyFramed G φ a Λ r₀ B

/-- **N0a/N0b output (the hardest piece).** For every stage, chord triple and broken pair there are
axes `a` whose round Hamiltonian is the stage Hamiltonian, and a bound `Λ`, such that for all large
`R` the literal preglue of the original construction carries a rotation transport of its
straightened core whose true jet (straightened position, frame matrices and their first strip
derivatives) is bounded by `Λ` on the closed strip. -/
def UniformPreglueJets : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ (a : Dart E → Vec3) (Λ : ℝ),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian ∧
        ∀ᶠ R : ℝ in atTop, ∃ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
          (h : OriginalConstruction G φ P s input middle output u v R m)
          (T : StripProductTransport ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a)),
          ∀ z ∈ Floer.closedStrip,
            ‖mixedStageCompatibleCoreSpatialJetAt G a
              (FullPhysicalPreglue.core G (h.physical G φ P)) T z‖ ≤ Λ

/-- **N0c.** Uniform tube and coefficient section: for every stage, axes `a` with the stage
Hamiltonian and bound `Λ` there is `r₀ > 0` such that every original-construction preglue (any pair,
any `R`) with a transport whose true jet is bounded by `Λ` is the centre of a restored preglue with
that transport's frame bounds `(a, Λ, r₀)`. -/
def UniformFramedCoefficientSections : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (a : Dart E → Vec3) (Λ : ℝ),
      (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
      ∃ r₀ > (0 : ℝ),
        ∀ (input middle output : mixedStageChord G (P.data s) s)
          (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) (R : ℝ)
          (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
          (h : OriginalConstruction G φ P s input middle output u v R m)
          (T : StripProductTransport ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a)),
          (∀ z ∈ Floer.closedStrip,
            ‖mixedStageCompatibleCoreSpatialJetAt G a
              (FullPhysicalPreglue.core G (h.physical G φ P)) T z‖ ≤ Λ) →
          ∃ B : RestoredPreglue G φ P u v R δ, B.map = m ∧ UniformlyFramed G φ a Λ r₀ B

/-! ## Recorded shape that is not the action -/

/-- **Not the action, and not true as a statement about arbitrary restored preglues.** A uniform
estimate for *every* restored preglue of the pair at every large neck. The structure
`RestoredPreglue` admits tubes of arbitrarily small radius (`exists_mixedStageCompatibleCore_spatialStripTube`
takes any cap `ε > 0`), so no fixed ball lies in every region, and it admits transports with
unbounded derivatives. Recorded only to document why the action is stated on a frame class. -/
def NonlinearEstimateEveryRestored : Prop :=
  ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ B : RestoredPreglue G φ P u v R δ, RemainderEstimateAt G φ B ρ K

/-! ## Compiled assemblies -/

/-- The construction packages give framed restored preglues for all large necks. -/
theorem framedRestoredPreglueExists_of_packages
    (hJets : UniformPreglueJets G φ) (hSections : UniformFramedCoefficientSections G φ) :
    FramedRestoredPreglueExists G φ := by
  intro axes ε F aL P δ hw s input middle output u v
  obtain ⟨a, Λ, hH, hEventually⟩ := hJets P hw s input middle output u v
  obtain ⟨r₀, hr₀, hSection⟩ := hSections P hw s a Λ hH
  refine ⟨a, Λ, r₀, hr₀, ?_⟩
  filter_upwards [hEventually] with R hR
  obtain ⟨m, h, T, hT⟩ := hR
  obtain ⟨B, _, hB⟩ := hSection input middle output u v R m h T hT
  exact ⟨B, hB⟩

/-- The composite follows from the existence of framed restored preglues (the frame action)
and the class estimate (the action); all constants are chosen before the neck parameter. -/
theorem nonlinearEstimatesProperStage_of_packages
    (hExists : FramedRestoredPreglueExists G φ) (hEstimate : FramedRemainderEstimate G φ) :
    NonlinearEstimatesProperStage G φ := by
  intro axes ε F aL P δ hw s input middle output u v
  obtain ⟨a, Λ, r₀, hr₀, hEventually⟩ := hExists P hw s input middle output u v
  obtain ⟨ρ, hρ, K, hK, hClass⟩ := hEstimate P hw s a Λ r₀ hr₀
  exact ⟨a, Λ, r₀, ρ, K, hr₀, hρ, hK, hEventually,
    fun R B hB ↦ hClass input middle output u v R B hB⟩

/-- The full assembly from the four package statements. -/
theorem nonlinearEstimatesProperStage_of_allPackages
    (hJets : UniformPreglueJets G φ) (hSections : UniformFramedCoefficientSections G φ)
    (hEstimate : FramedRemainderEstimate G φ) :
    NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage_of_packages G φ
    (framedRestoredPreglueExists_of_packages G φ hJets hSections) hEstimate

end JainFirst.Unconditional.StageGluing.Nonlinear
