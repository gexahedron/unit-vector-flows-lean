module

public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Core
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly

/-!
# The continuation nonlinear remainder on the admissible retained types

Blueprint action `continuation-maps--breaking-nonlinear-remainder`, lane
`continuation_breaking_nonlinear`.

The admissible retained families of `continuation-maps--breaking-uniform-frames` are the TYPES
`NegativeCompactFrames` / `PositiveCompactFrames` (sphere-product target, the eight compact
constructors of `PaperContinuation`) and `NegativeMovingFrames` / `PositiveMovingFrames`
(edge-first ambient, `selectedMoving`). The estimate of `Core.lean` holds for EVERY member of these
types (hence also for a neck-continuous member that
`continuation-maps--breaking-equation-continuity` may re-select): the radius and the constant are
the named functions `fixedRemainderRadius`, `fixedRemainderConstant` of the member's coefficient
data fixed before the neck length, and the estimate holds at every neck length `R ≥ start`.
Raising the threshold (`.mono`) keeps both constants.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingNonlinear

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

/-! ## The compact class (sphere-product target) -/

section Compact

variable {D : Type} [Fintype D]

attribute [local instance] ContinuationBreakingFrames.assemblyJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- **The remainder bound of every admissible negative compact family** (`NegativeCompactFrames`):
the named radius and constant of its fixed coefficient data, with the estimate at every neck length
`R ≥ start`, about `negativeBreakingPreglue C w u`. -/
def negativeCompactRemainderBound {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeCompactFrames lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    BreakingRemainderBound T.toBreakingFrameFamily :=
  familyRemainderBound T.toBreakingFrameFamily hδ

/-- **The remainder bound of every admissible positive compact family** (`PositiveCompactFrames`),
about `positiveBreakingPreglue C w u`. -/
def positiveCompactRemainderBound {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveCompactFrames lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    BreakingRemainderBound T.toBreakingFrameFamily :=
  familyRemainderBound T.toBreakingFrameFamily hδ

/-- **The estimate on every admissible negative compact family**, with the named constants of its
fixed coefficient data, at every neck length `R ≥ start`. -/
theorem negativeCompact_remainderEstimate {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeCompactFrames lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    FamilyRemainderEstimate T.toBreakingFrameFamily (fixedRemainderRadius T.coefficients hδ)
      (fixedRemainderConstant T.coefficients hδ) :=
  (negativeCompactRemainderBound T hδ).estimate

/-- **The estimate on every admissible positive compact family.** -/
theorem positiveCompact_remainderEstimate {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveCompactFrames lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    FamilyRemainderEstimate T.toBreakingFrameFamily (fixedRemainderRadius T.coefficients hδ)
      (fixedRemainderConstant T.coefficients hδ) :=
  (positiveCompactRemainderBound T hδ).estimate

/-- **Only thresholds may increase** (negative compact): the raised family `T.mono R₁ h` has the
same coefficient data, hence the same radius and constant. -/
theorem negativeCompact_mono_coefficients {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeCompactFrames lowerBrane upperBrane δ C w u) (R₁ : ℝ) (h : T.start ≤ R₁) :
    (T.mono R₁ h).coefficients = T.coefficients :=
  rfl

/-- **Only thresholds may increase** (positive compact). -/
theorem positiveCompact_mono_coefficients {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveCompactFrames lowerBrane upperBrane δ C w u) (R₁ : ℝ) (h : T.start ≤ R₁) :
    (T.mono R₁ h).coefficients = T.coefficients :=
  rfl

end Compact

/-! ## The moving class (edge-first ambient) -/

section Moving

variable {D : Type} [Fintype D]

attribute [local instance] ContinuationBreakingFrames.movingAssemblyBaseNormedGroup
  ContinuationBreakingFrames.movingAssemblyBaseNormedSpace
  ContinuationBreakingFrames.movingAssemblyFeatureNormedSpace
  ContinuationBreakingFrames.movingAssemblyFeatureDerivativeNormedSpace
  ContinuationBreakingFrames.movingAssemblyJetNormedSpace
  ContinuationBreakingFrames.movingAssemblyJetProper

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))} {δ : ℝ}
  {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- **The remainder bound of every admissible negative moving family** (`NegativeMovingFrames`):
the named radius and constant of its fixed coefficient data, with the estimate at every neck length
`R ≥ start`, about `negativeBreakingPreglue C w u`. -/
def negativeMovingRemainderBound
    {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    BreakingRemainderBound T.toBreakingFrameFamily :=
  familyRemainderBound T.toBreakingFrameFamily hδ

/-- **The remainder bound of every admissible positive moving family** (`PositiveMovingFrames`),
about `positiveBreakingPreglue C w u`. -/
def positiveMovingRemainderBound
    {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    BreakingRemainderBound T.toBreakingFrameFamily :=
  familyRemainderBound T.toBreakingFrameFamily hδ

/-- **The estimate on every admissible negative moving family**, with the named constants of its
fixed coefficient data, at every neck length `R ≥ start`. -/
theorem negativeMoving_remainderEstimate
    {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    FamilyRemainderEstimate T.toBreakingFrameFamily (fixedRemainderRadius T.coefficients hδ)
      (fixedRemainderConstant T.coefficients hδ) :=
  (negativeMovingRemainderBound T hδ).estimate

/-- **The estimate on every admissible positive moving family.** -/
theorem positiveMoving_remainderEstimate
    {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    FamilyRemainderEstimate T.toBreakingFrameFamily (fixedRemainderRadius T.coefficients hδ)
      (fixedRemainderConstant T.coefficients hδ) :=
  (positiveMovingRemainderBound T hδ).estimate

/-- **Only thresholds may increase** (negative moving): same coefficient data after `.mono`. -/
theorem negativeMoving_mono_coefficients
    {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u) (R₁ : ℝ)
    (h : T.start ≤ R₁) :
    (T.mono R₁ h).coefficients = T.coefficients :=
  rfl

/-- **Only thresholds may increase** (positive moving). -/
theorem positiveMoving_mono_coefficients
    {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u) (R₁ : ℝ)
    (h : T.start ≤ R₁) :
    (T.mono R₁ h).coefficients = T.coefficients :=
  rfl

end Moving

end JainFirst.Unconditional.ContinuationBreakingNonlinear
