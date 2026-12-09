module

public import JainFirst.Unconditional.ContinuationEquationContinuity.Paper
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# One coherent retained choice for the full paper continuity statement

The original retained data types are preserved. Each matched pair is chosen
directly from the stronger existential whose predicate jointly retains the
whole-fibre readout law and the full local native/C1 conclusion. Its
`choose_spec` certifies both properties of that same family. Passing through
an unqualified `Nonempty` or continuity-only choice would discard this
relationship and is not used here.

The nine-branch paper certificate is a predicate on the literal original
`RetainedPaperFrames` type. `continuousRetainedPaperFrames` is the explicit
projection of a strengthened subtype, and the final theorem certifies that
same projected value. The older selector is left unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

attribute [local instance] paperCompactJetProper

/-- The whole-fibre readout law and full continuity of the exact compact
families stored in the original retained-data value. Naturality is retained
before the base neck and source-gauge quantifiers. -/
def RetainedCompactIsContinuous
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval,D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    let S := T.negative input x y w u
    CompactReadoutNatural S.coefficients ∧
    ∀ a : Ici S.start, ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici S.start ↦ (S.frames R R.property).planes) a,
      ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici S.start ↦ S.frames R R.property) G hδ) ∧
  (∀ (output : C(ChordInterval,D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    let S := T.positive output x y w u
    CompactReadoutNatural S.coefficients ∧
    ∀ a : Ici S.start, ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici S.start ↦ (S.frames R R.property).planes) a,
      ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici S.start ↦ S.frames R R.property) G hδ)

/-- Choose each compact family directly from its stronger existential, so
the retained family, readout law and continuity certificate are selected
together. -/
def retainCompactContinuousFrames
    (h : CompactContinuousFramesOf K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) :
    {T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp // RetainedCompactIsContinuous T} := by
  refine ⟨{
    negative := fun input x y w u ↦ (h.1 input x y w u).choose
    positive := fun output x y w u ↦ (h.2 output x y w u).choose
  }, ?_, ?_⟩
  · intro input x y w u
    exact (h.1 input x y w u).choose_spec
  · intro output x y w u
    exact (h.2 output x y w u).choose_spec

end Compact

section Moving

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

attribute [local instance] paperMovingBaseNormedGroup paperMovingBaseNormedSpace
  paperMovingFeatureNormedSpace paperMovingFeatureDerivativeNormedSpace
  paperMovingJetNormedSpace paperMovingJetProper

variable {rW : ℝ}
  {hrW : 0 < rW}
  {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ}
  {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The whole-fibre base-readout law and full continuity of the original
physical moving families stored in one original retained-data value. -/
def RetainedMovingIsContinuous
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval,Target)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    let S := T.negative input x y w u
    FullFibreReadoutNatural S.baseReadout ∧
    ∀ a : Ici S.start, ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici S.start ↦ (S.frames R R.property).planes) a,
      ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici S.start ↦ S.frames R R.property) G hδ) ∧
  (∀ (output : C(ChordInterval,Target)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    let S := T.positive output x y w u
    FullFibreReadoutNatural S.baseReadout ∧
    ∀ a : Ici S.start, ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici S.start ↦ (S.frames R R.property).planes) a,
      ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici S.start ↦ S.frames R R.property) G hδ)

/-- The moving choice uses the joint readout-and-continuity witness itself,
so neither certificate is discarded before the family is selected. -/
def retainMovingContinuousFrames
    (h : MovingContinuousFramesOf W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) :
    {T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp // RetainedMovingIsContinuous T} := by
  refine ⟨{
    negative := fun input x y w u ↦ (h.1 input x y w u).choose
    positive := fun output x y w u ↦ (h.2 output x y w u).choose
  }, ?_, ?_⟩
  · intro input x y w u
    exact (h.1 input x y w u).choose_spec
  · intro output x y w u
    exact (h.2 output x y w u).choose_spec

end Moving

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "Λ" => JainFirst.Analysis.HilbertParameters

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- Joint readout naturality and continuity for the literal original retained
paper-data type, with all nine original branch types checked separately. -/
def PaperRetainedIsContinuous (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactIsContinuous (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ b, RetainedMovingIsContinuous (T b)

/-- One coherent retained subtype for every original paper problem. The
choice at each matched pair is made from the joint naturality-and-continuity
existential. -/
def retainedPaperFramesWithContinuity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    {T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem //
      PaperRetainedIsContinuous hQ W ordinaryAxes F aL δ problem T} := by
  cases problem with
  | ordinary Pm Pp s Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.ordinary Pm Pp s Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | compactPhysical i Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.compactPhysical i Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | compactFinal i Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.compactFinal i Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | ordinaryToIncoming Pord s Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.ordinaryToIncoming Pord s Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | incomingToOrdinary Pord s Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.incomingToOrdinary Pord s Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | selectedCompact pminus pplus i Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.selectedCompact pminus pplus i Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | ordinaryToSelectedIncoming Pord s p Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.ordinaryToSelectedIncoming Pord s p Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | selectedIncomingToOrdinary Pord s p Kf =>
    let S := fun b ↦ retainCompactContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.selectedIncomingToOrdinary Pord s p Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩
  | selectedMoving s he p bCyl forward Kf =>
    let S := fun b ↦ retainMovingContinuousFrames
      (paperContinuousFrames hQ W ordinaryAxes F aL hδ (.selectedMoving s he p bCyl forward Kf) b)
    exact ⟨fun b ↦ (S b).val,fun b ↦ (S b).property⟩

/-- Explicit projection to the unchanged original retained-data type.
Every subsequent consumer of this value uses exactly the certified families. -/
def continuousRetainedPaperFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem :=
  (retainedPaperFramesWithContinuity hQ W ordinaryAxes F aL hδ problem).val

/-- All nine original paper problems have whole-fibre readout naturality and
full native/C1 continuity about the same explicitly retained original frame
families, at the same weight. -/
theorem continuousRetainedPaperFrames_continuous (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperRetainedIsContinuous hQ W ordinaryAxes F aL δ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem) :=
  (retainedPaperFramesWithContinuity hQ W ordinaryAxes F aL hδ problem).property

/-- The projected certified choice retains the complete original preglue
problem and the exact coordinates in every paper constructor. -/
theorem continuousRetainedPaperFrames_toPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingPreglue hQ W ordinaryAxes F aL problem :=
  PaperBreakingFrames.toPreglue hQ W ordinaryAxes F aL δ problem
    (RetainedPaperFrames.toFrames hQ W ordinaryAxes F aL δ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem))

end Paper

end JainFirst.Unconditional.ContinuationEquationContinuity
