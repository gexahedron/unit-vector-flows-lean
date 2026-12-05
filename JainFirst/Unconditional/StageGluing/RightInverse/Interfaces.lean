module

public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientWeight
public import JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge

/-!
# Uniform right inverse at the selected-stage preglue: statements (no proofs)

Blueprint action `uniform-right-inverse--proper-stage` ("Invert proper-stage face operators"):
"The full physical selected-stage broken-pair splice derivative has a right inverse with norm
bounded uniformly for all sufficiently large neck lengths." Inputs (proved): `mixed-regularity`,
`strip-gluing--stage-preglue`, `preglue-error--proper-stage`. Consumer:
`strip-gluing--stage-completed-correction` (Newton step `StripGluing.exists_unique_zero_in_slice`,
which takes any bounded right inverse `Q` of the operator in its remainder, `‖Q‖ ≤ B`, no
complement condition).

## The retained objects

* `P : OrdinaryStageFamily G φ a F aL` (node `ordinary-stage-data`), a weight `hw : StageWeight G φ P δ`
  (node `mixed-regularity--selected-weight`) and the regularity of its retained sections
  `AllStripsRegular G φ P hw` (node `mixed-regularity`, `mixedRegularityAll`).
* A matching broken pair `u : Strip (P.data s) middle output`, `v : Strip (P.data s) input middle`
  of a stage `s ≠ ∅`, and for a neck length `R` a restored preglue
  `B : RestoredPreglue G φ P u v R δ` (node `preglue-error--proper-stage`,
  `OrdinaryStagePreglueEquation.lean`): the literal preglue map `B.map` with its construction
  certificate (`OriginalConstruction.height` with the chart `selectedChart` chosen from the middle
  chord before the strips and the neck), the axes, a rotation transport `B.transport` of the
  straightened preglue core, the completed coefficient section `B.coefficientSection` and the
  measured centre offset `B.offset`.
* The splice derivative `spliceDerivative B` is the derivative at the centre of the restored
  completed equation `B.coefficientSection.equation B.offset` (`CoefficientSection.equation_hasFDerivAt_zero`;
  `B.nativeChart.sectionMap` is that equation). It acts
  `StripW1p δ (restoredPlanes B) 4 → StripLp 4`. The target is the same `L⁴` for every `R`; the
  source is the weight-`δ` completion on the moving trace planes `restoredPlanes B`, which depend on
  the preglue core (hence on `R`) and on the transport `B.transport`. The norm of the source is the
  fixed raw jet norm `‖e^{δ|s|}(ξ, ∂ₛξ, ∂ₜξ)‖_{L⁴}`, so the planes change the subspace, not the norm.

## Why the action is an existence statement in `B`

`RestoredPreglue` retains a transport chosen by bare existence
(`exists_stripProductTransport_certified`, `exists_preglueCoefficientSection`); nothing bounds its
derivatives uniformly in `R`. The operator norms of the frame changes between two transports of the
same preglue are governed by the derivative of the transition, so a bound "for every restored
preglue `B`" is not provable from the inputs (and fails for transports oscillating on the neck).
The action therefore asserts, for every sufficiently large `R`, a restored preglue of the same
literal preglue (same `P`, weight, broken pair, chart, map and equation type) with a right inverse
of norm at most `M`, `M` fixed before `R`. Its centre value has the same norm for every `B`
(`RestoredErrorForEvery`), so the proved error bound applies to the `B` of this action; the
consumer's nonlinear estimate must be proved for the same `B` (see `PLAN.md`).

The blueprint record (5 Dec 2026) binds the inverse to the retained family of the action
`strip-gluing--stage-uniform-frames` (`Frames.retainedFrames`, `StageGluing/Frames/Main.lean`) (restored preglues with frame bounds fixed before the neck
parameter), on which the nonlinear estimate is proved (`Nonlinear/Main.lean`); the ∃-form in this
file is the survey's shape and is weaker than that record.

## Stages

Only stages `s ≠ ∅` (these are height stages; the full stage with disjoint final supports has no
chords). The regularity input exists only there. The base stage `∅` would need
`mixed-regularity--base-stage` (open) and is recorded as `BaseStageUniformRightInverse`, not part
of this action.

Every `def … : Prop` is a statement. `Assembly.lean` proves the action from the package
statements `ModelInversesAll` and `SplicedComparisonAll`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The splice derivative of a restored preglue -/

/-- The moving trace planes of the restored completed equation of `B`: the frame images of the
tangent planes of the two original branes along the straightened preglue core, read in the
transport `B.transport`. -/
def restoredPlanes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  mixedStageCompatibleCoreSpatialPlanes G φ B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport

/-- **The splice derivative** of the restored preglue `B`: the derivative at the centre of its
restored completed equation (`CoefficientSection.equation_hasFDerivAt_zero`), from the weight-`δ`
completion on `restoredPlanes B` to `L⁴`. -/
def spliceDerivative {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    StripW1p δ (restoredPlanes B) 4 →L[ℝ] StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 :=
  B.coefficientSection.tube.spatialLinearization B.coefficientSection.background
    B.coefficientSection.domain B.coefficientSection.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure)
    B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth

/-- The coefficient symbol of `spliceDerivative B`: `j ↦ j.2.1 + G(bg z, 0) j.2.2 + ∂ₓF(bg z, 0) j.1`
at the true jet background (`spatialCentreJetCoefficient_ae`); `spliceDerivative B` is the jet
operator of this symbol (`spatialLinearization_eq_centreJetOperator`). -/
def spliceCoefficient {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) :
    Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
  B.coefficientSection.tube.spatialCentreJetCoefficient B.coefficientSection.background
    B.coefficientSection.domain B.coefficientSection.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) (P.data s).complexStructure)
    B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth

/-- `B`'s splice derivative has a right inverse of norm at most `M`. -/
def HasRightInverseLE {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (M : ℝ) : Prop :=
  ∃ Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p δ (restoredPlanes B) 4,
    (spliceDerivative B).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ M

/-! ## The action -/

/-- The action for one member `P` with weight `hw`: for every stage `s ≠ ∅` and every matching
broken pair `(u, v)` of `P(s)` there is `M > 0`, fixed before the neck length, such that for every
sufficiently large `R` some restored preglue of the literal preglue of `(u, v)` at neck `R`
(`RestoredPreglue G φ P u v R δ`) has a splice-derivative right inverse of norm `≤ M`.
`M` and the threshold depend on the broken pair; a finite carrier takes their maximum. -/
def StageUniformRightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) : Prop :=
  ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ B : RestoredPreglue G φ P u v R δ, HasRightInverseLE B M

/-- **Action `uniform-right-inverse--proper-stage`.** For every member `P` of a class
`𝒫(a, F, aL)`, every weight `δ` of `P` (`StageWeight`) at which the retained sections of all
strips of all stages `s ≠ ∅` are regular (`AllStripsRegular`, the conclusion of
`mixedRegularityAll` for the selected member), the splice derivatives of the restored preglues of
`P` have uniformly bounded right inverses (`StageUniformRightInverse`). -/
def UniformRightInverseProperStage {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ), AllStripsRegular G φ P hw → StageUniformRightInverse G φ P δ

/-- **Consumer form.** The same restored preglue carries the proved error bound and the uniform
right inverse: the rate `κ` before the broken pair, then `K` and `M` before the neck. It follows
from `UniformRightInverseProperStage` and `RestoredErrorForEvery`. -/
def StageUniformRightInverseWithError {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) : Prop :=
  ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s),
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ K > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ B : RestoredPreglue G φ P u v R δ,
        ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) ∧ HasRightInverseLE B M

/-- **Bridging package `P0`.** The proved error bound (`exists_allStage_restoredPreglue_error`)
holds for **every** restored preglue of the literal preglue, not only for the one it constructs:
the centre value is the offset, whose norm is the weighted norm of the physical residual of the
same map (`CoefficientSection.centreResidual_norm`, the centre frame is an isometry), and the
literal preglue map is unique (`PhysicalPreglue` fixes it on the closed strip). -/
def RestoredErrorForEvery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ},
    StageWeight G φ P δ → ∀ (s : Finset E), s ≠ ∅ →
    ∀ (input middle output : mixedStageChord G (P.data s) s),
      ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
        ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
          ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R))

/-! ## Not part of the action -/

/-- **Not part of the action; not provable from its inputs.** The same right-inverse bound for the
base stage `∅`. It needs onto derivatives at the strips of `P(∅)` (action
`mixed-regularity--base-stage`, open: product nondegeneracy, a product end gap above `δ`, a product
section chart) besides a base splice construction. -/
def BaseStageUniformRightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) : Prop :=
  ∀ (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ B : RestoredPreglue G φ P u v R δ, HasRightInverseLE B M

/-- **Not provable from the inputs (recorded to fix the quantifier).** The bound for *every*
restored preglue: `RestoredPreglue` does not bound its transport uniformly in `R`. -/
def UniformRightInverseEveryRestored {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ) : Prop :=
  ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ, HasRightInverseLE B M

/-! ## Package statements

The proof follows the fixed-weight three-piece splice of the local model
(`TrineHeightGluingInverse.lean`, engine `exists_uniform_fixedWeight_nativeSplice_rightInverse`):
two directional component models (`u` with directional weight `-δ`, `v` with `+δ`) and the
stationary neck model in the selected middle chart with the complete smooth weight transition. -/

/-- Completed physical sections of the two components used as the exterior models: completed
sections of `u` and `v` whose rotation frames have certified tails (as produced by
`exists_stripProductTransport_certified`), so that their end frames and tail formulas are available
for the directional Fredholm theory and for splicing. They need not be the retained sections
`selectedSection`; their surjectivity comes from the retained ones by `frameConjugacy`, whose
coefficient-domain hypothesis is recorded here. -/
structure SpliceModels {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) (δ : ℝ) where
  /-- The left model section (component `u`, translated by `+R`). -/
  left : CompletedPhysicalSection G φ a u δ
  /-- The right model section (component `v`, translated by `-R`). -/
  right : CompletedPhysicalSection G φ a v δ
  /-- The left frame has certified tails. -/
  left_certified : ∀ d : Dart E, SphereStripCertifiedTails
    (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d)
    (left.frame.coords d).matrix
  /-- The right frame has certified tails. -/
  right_certified : ∀ d : Dart E, SphereStripCertifiedTails
    (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a) d)
    (right.frame.coords d).matrix
  /-- The coefficient domain of the left section lies in the geometric coefficient domain. -/
  left_domain : left.domain ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) left.tube.radius ⊆
    roundGraphSpatialPrimary ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ a (MixedStageCompatibleCoreMap.ofStrip G u)
  /-- The coefficient domain of the right section lies in the geometric coefficient domain. -/
  right_domain : right.domain ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) right.tube.radius ⊆
    roundGraphSpatialPrimary ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ a (MixedStageCompatibleCoreMap.ofStrip G v)

/-- The coefficient symbol of a completed physical section (its linearization is the jet operator
of this symbol at the section's weight). -/
def sectionCoefficient {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ a u δ) :
    Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
  C.tube.spatialCentreJetCoefficient C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ a (MixedStageCompatibleCoreMap.ofStrip G u)
      A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ a (MixedStageCompatibleCoreMap.ofStrip G u)
      A.complexStructure)
    C.principal_smooth C.residual_smooth

/-- The two constant trace planes of the selected middle chart (lower: vertex brane, upper:
inverse-flow image of the stage brane). -/
def middleTrace {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {s : Finset E} (hs : s ≠ ∅)
    (middle : mixedStageChord G (P.data s) s) (side : Bool) :
    Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  if side then (selectedChart G φ P hs middle).upperPlane
  else (selectedChart G φ P hs middle).lowerPlane

/-- The constant principal part of the neck model: the round product structure pushed forward by
the selected middle chart at its centre. -/
def middlePrincipal {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {s : Finset E} (hs : s ≠ ∅)
    (middle : mixedStageChord G (P.data s) s) :
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  (potentialProductStructure (Dart E)).chartPushforward
    (selectedChart G φ P hs middle).chart.toOpenPartialHomeomorph 0

/-- The three model trace-plane fields: left section, constant middle chart, right section. -/
def modelPlanes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    (M : SpliceModels G φ P u v δ) (hs : s ≠ ∅) :
    Fin 3 → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  ![M.left.planes, fun side _ ↦ middleTrace P hs middle side, M.right.planes]

/-- The three model symbols at weight zero, with exactly the signs of the fixed growing-weight
splice: left directional `-δ`, stationary neck with the complete smooth weight transition, right
directional `+δ` (`trineHeightGluingLocalCoefficients` in the local model). -/
def modelSymbols {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    (M : SpliceModels G φ P u v δ) (hs : s ≠ ∅) :
    Fin 3 → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
  ![stripDirectionalSymbol (sectionCoefficient M.left) (-δ),
    stripSmoothWeightSpliceSymbol (constantStripJetSymbol (middlePrincipal P hs middle)) δ,
    stripDirectionalSymbol (sectionCoefficient M.right) δ]

/-- **Package statement (local models).** Each of the three model operators has a bounded right
inverse at weight zero. -/
def ModelInverses {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    (M : SpliceModels G φ P u v δ) (hs : s ≠ ∅) : Prop :=
  ∀ i : Fin 3, ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p 0 (modelPlanes M hs i) 4,
    (stripJetOperator 0 (modelPlanes M hs i) 4 (modelSymbols M hs i)).comp I =
      ContinuousLinearMap.id ℝ _

/-- **Package statement (spliced comparison).** A family of restored preglues of the literal
preglue, one for every neck length past `R₁`, and the localized comparison with the three models:
for every `ε > 0` and every large `R` there are trace-preserving fibre maps between the shifted
model planes and `restoredPlanes`, forming a partition of the identity, with source and target
bounds `B₀`, `B₁` fixed before `ε` and `R`, whose symbol defects against the smooth weight
transition of `spliceCoefficient` are at most `ε`. These are exactly the hypotheses of
`exists_uniform_fixedWeight_nativeSplice_rightInverse`. -/
def SplicedComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    (M : SpliceModels G φ P u v δ) (hs : s ≠ ∅) : Prop :=
  ∃ (B₀ B₁ R₁ : ℝ) (Bfam : ∀ R : ℝ, R₁ ≤ R → RestoredPreglue G φ P u v R δ),
    0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : R₁ ≤ R,
      ∃ (b : ∀ i : Fin 3, StripFibreMap
          (shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i))
          (restoredPlanes (Bfam R hR)))
        (c : ∀ i : Fin 3, StripFibreMap (restoredPlanes (Bfam R hR))
          (shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i))),
        (∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
          ∑ i, (b i).toFun z ((c i).toFun z w) = w) ∧
        (∀ i, ‖(b i).sourceMap 0 4‖ ≤ B₀ ∧ ‖(c i).targetMap 4‖ ≤ B₁) ∧
        ∀ i, ∀ᵐ z ∂(volume.restrict Floer.openStrip),
          ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient (Bfam R hR)) δ z).comp
              (stripFibreJetField (b i).toFun z) -
            ((b i).toFun z).comp (modelSymbols M hs i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε

/-- **Package D (local models), all pairs.** Given the regularity of the retained sections, every
choice of model sections has the three model right inverses (directional Fredholm by the end
models of `StageWeight` at `±δ`, surjectivity at weight `δ` from `AllStripsRegular` through
`frameConjugacy`, `exists_stripDirectional_rightInverse`; the neck by the end-model invertibility
of `StageWeight` transported to the selected chart and `stationary_smoothWeightSplice_isInvertible`). -/
def ModelInversesAll {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ), AllStripsRegular G φ P hw →
    ∀ (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
      (M : SpliceModels G φ P u v δ), ModelInverses M hs

/-- **Packages A–C (spliced comparison), all pairs.** Every matching broken pair of every stage
`s ≠ ∅` has model sections and a spliced family of restored preglues with the localized
comparison. No regularity is used. -/
def SplicedComparisonAll {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ M : SpliceModels G φ P u v δ, SplicedComparison M hs

end JainFirst.Unconditional.StageGluing.RightInverse
