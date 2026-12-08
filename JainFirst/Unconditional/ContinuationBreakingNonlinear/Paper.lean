module

public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Classes
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# The continuation nonlinear remainder on the retained family of every required problem

Blueprint action `continuation-maps--breaking-nonlinear-remainder` ("Bound the continuation
nonlinear remainder"), lane `continuation_breaking_nonlinear`:

"For each required selected K there are ρ>0 and C≥0 such that, for every allowed breaking b and
sufficiently large R, the retained section F_b,R is defined on the closed source ball of radius ρ
and its remainder N_b,R(x)=F_b,R(x)-F_b,R(0)-DF_b,R(0)x satisfies
‖N_b,R(x)-N_b,R(y)‖≤C(‖x‖+‖y‖)‖x-y‖ there. The constants are uniform over the finite retained
breaking carrier and neck lengths."

The retained family is THE family `retainedPaperFrames` of `continuation-maps--breaking-uniform-frames`
(`ContinuationBreakingFrames/Paper.lean`), not re-chosen: for every `PaperContinuation` problem (all
nine constructors), every member of its stored family (the selected regular member included), both
sides and every matched pair `(w, u)`.

* (a) per pair: `CompactRemainderBounds T` / `MovingRemainderBounds T` hold, as FIELDS, for every
  negative and every positive matched pair of a retained datum `T`, a `BreakingRemainderBound` of its
  retained family (radius, constant, and the estimate at every neck length `R ≥ start`);
  `compactRemainderBounds T hδ` / `movingRemainderBounds T hδ` construct them with the named
  constants of the fixed coefficient data of each pair (independent of `R`);
  `PaperRemainderBounds … problem T` (a `Type`-valued `match` mirroring `RetainedPaperFrames`) and
  `paperRemainderBounds … hδ problem`, about `retainedPaperFrames … hδ problem`.
* (b) finite carriers: `compactEstimateAt T b ρ C` / `movingEstimateAt T b ρ C` (the estimate of the
  retained family at the matched pair `b : BreakingIndex …`), `compactStartAt` / `movingStartAt` (its
  start), and `compact_exists_uniform_of_finite` / `moving_exists_uniform_of_finite`: for EVERY finite
  set of matched pairs one radius, one constant and one neck threshold. The finite carrier of allowed
  breakings is the Open action `continuation-maps--breaking-carrier-finite` (an input of the
  consumers); the consumer instantiates the finite set with it.
* The action: `paperNonlinearRemainder`: for every problem, every member and every finite set of
  matched pairs of that member, one `ρ > 0`, one `C ≥ 0` and one `N` such that, for every pair of
  the set and every `R ≥ N` (indeed every `R ≥` its start ≤ `N`), the closed source ball of radius
  `ρ` of the retained section at `R` lies in the coordinate region of its tube and the quadratic
  remainder estimate with constant `C` holds there, relative to the actual derivative of the section
  at the centre. Only `0 ≤ δ` and the parameters of `PaperContinuation` are used; `δ` is the index of
  the retained family (consumers instantiate it at the original retained weight).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingNonlinear

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

/-! ## The retained frames of one sphere-product datum -/

section RetainedCompact

variable {D : Type} [Fintype D]

attribute [local instance] ContinuationBreakingFrames.assemblyJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The per-pair remainder bounds of the retained frames of one sphere-product datum**, as
FIELDS: for every negative and every positive matched pair, a radius, a constant and the estimate
of its retained family at every neck length `R ≥ start`. -/
structure CompactRemainderBounds
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) where
  /-- The bound of the retained family of every negative matched pair. -/
  negative : ∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    BreakingRemainderBound (T.negative input x y w u).toBreakingFrameFamily
  /-- The bound of the retained family of every positive matched pair. -/
  positive : ∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    BreakingRemainderBound (T.positive output x y w u).toBreakingFrameFamily

/-- **The per-pair remainder bounds of the retained frames**: for each matched pair the named
radius and constant of the coefficient data of ITS retained family (fixed before the neck
length). -/
def compactRemainderBounds
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) (hδ : 0 ≤ δ) : CompactRemainderBounds T where
  negative input x y w u := negativeCompactRemainderBound (T.negative input x y w u) hδ
  positive output x y w u := positiveCompactRemainderBound (T.positive output x y w u) hδ

/-- The estimate of the retained family of the matched pair `b`, with radius `ρ` and constant
`C`. -/
def compactEstimateAt
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (ρ C : ℝ) : Prop :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ =>
      FamilyRemainderEstimate (T.negative input x y w u).toBreakingFrameFamily ρ C
  | .inr ⟨output, x, y, w, u⟩ =>
      FamilyRemainderEstimate (T.positive output x y w u).toBreakingFrameFamily ρ C

/-- The start of the retained family of the matched pair `b`. -/
def compactStartAt
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : ℝ :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ => (T.negative input x y w u).start
  | .inr ⟨output, x, y, w, u⟩ => (T.positive output x y w u).start

/-- The estimate at a matched pair persists for a smaller radius and a larger constant. -/
theorem compactEstimateAt_anti
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) {ρ C ρ' C' : ℝ}
    (hρ : ρ' ≤ ρ) (hC : C ≤ C') (h : compactEstimateAt T b ρ C) : compactEstimateAt T b ρ' C' := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact FamilyRemainderEstimate.anti h hρ hC
  · exact FamilyRemainderEstimate.anti h hρ hC

/-- **Per pair**: the estimate at every matched pair holds with the named constants of the
coefficient data of its retained family. -/
theorem compactEstimateAt_of_bounds
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) (hδ : 0 ≤ δ) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), compactEstimateAt T b ρ C := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · let B := (compactRemainderBounds T hδ).negative input x y w u
    exact ⟨B.radius, B.radius_pos, B.constant, B.constant_nonneg, B.estimate⟩
  · let B := (compactRemainderBounds T hδ).positive output x y w u
    exact ⟨B.radius, B.radius_pos, B.constant, B.constant_nonneg, B.estimate⟩

/-- **Uniform over every finite set of matched pairs** of one sphere-product datum: one radius
`ρ > 0`, one constant `C ≥ 0` and one neck threshold `N` such that every pair of the set has its
retained family started by `N` and the estimate with `ρ` and `C` at every neck length from its
start on. -/
theorem compact_exists_uniform_of_finite
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) (hδ : 0 ≤ δ) (S : Set (BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p))
    (hS : S.Finite) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ N : ℝ,
      ∀ b ∈ S, compactStartAt T b ≤ N ∧ compactEstimateAt T b ρ C := by
  have : Finite S := hS.to_subtype
  obtain ⟨ρ, hρ, C, hC, hP⟩ := exists_uniform_of_finite (fun (b : S) ρ C ↦ compactEstimateAt T b ρ C)
    (fun b ρ C ρ' C' hρ' hC' h ↦ compactEstimateAt_anti T b hρ' hC' h)
    (fun b ↦ compactEstimateAt_of_bounds T hδ b)
  obtain ⟨N, hN⟩ := exists_le_of_finite (fun (b : S) ↦ compactStartAt T b)
  exact ⟨ρ, hρ, C, hC, N, fun b hb ↦ ⟨hN ⟨b, hb⟩, hP ⟨b, hb⟩⟩⟩

/-- **The action for one sphere-product datum**: uniform constants and threshold over every finite
set of matched pairs. -/
def CompactUniformOnFinite
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p
      Cm Cp) : Prop :=
  ∀ S : Set (BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p), S.Finite →
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ N : ℝ,
      ∀ b ∈ S, compactStartAt T b ≤ N ∧ compactEstimateAt T b ρ C

end RetainedCompact

/-! ## The retained frames of one edge-first datum -/

section RetainedMoving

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
  {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- **The per-pair remainder bounds of the retained frames of one edge-first datum**, as FIELDS:
for every negative and every positive matched pair, a radius, a constant and the estimate of its
retained family at every neck length `R ≥ start`. -/
structure MovingRemainderBounds
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) where
  /-- The bound of the retained family of every negative matched pair. -/
  negative : ∀ (input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pm L₀m L₁m) (w : ContinuationStrip K lower upper input x.val)
    (u : Strip Pm x y), BreakingRemainderBound (T.negative input x y w u).toBreakingFrameFamily
  /-- The bound of the retained family of every positive matched pair. -/
  positive : ∀ (output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (x y : HamiltonianChord Pp L₀p L₁p) (w : ContinuationStrip K lower upper x.val output)
    (u : Strip Pp y x), BreakingRemainderBound (T.positive output x y w u).toBreakingFrameFamily

/-- **The per-pair remainder bounds of the retained moving frames**: for each matched pair the named
radius and constant of the coefficient data of ITS retained family. -/
def movingRemainderBounds
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : MovingRemainderBounds T where
  negative input x y w u := negativeMovingRemainderBound (T.negative input x y w u) hδ
  positive output x y w u := positiveMovingRemainderBound (T.positive output x y w u) hδ

/-- The estimate of the retained moving family of the matched pair `b`. -/
def movingEstimateAt
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (ρ C : ℝ) : Prop :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ =>
      FamilyRemainderEstimate (T.negative input x y w u).toBreakingFrameFamily ρ C
  | .inr ⟨output, x, y, w, u⟩ =>
      FamilyRemainderEstimate (T.positive output x y w u).toBreakingFrameFamily ρ C

/-- The start of the retained moving family of the matched pair `b`. -/
def movingStartAt
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : ℝ :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ => (T.negative input x y w u).start
  | .inr ⟨output, x, y, w, u⟩ => (T.positive output x y w u).start

/-- The moving estimate at a matched pair persists for a smaller radius and a larger constant. -/
theorem movingEstimateAt_anti
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) {ρ C ρ' C' : ℝ}
    (hρ : ρ' ≤ ρ) (hC : C ≤ C') (h : movingEstimateAt T b ρ C) : movingEstimateAt T b ρ' C' := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact FamilyRemainderEstimate.anti h hρ hC
  · exact FamilyRemainderEstimate.anti h hρ hC

/-- **Per pair** (moving): the estimate at every matched pair with the named constants of its
retained family. -/
theorem movingEstimateAt_of_bounds
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), movingEstimateAt T b ρ C := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · let B := (movingRemainderBounds T hδ).negative input x y w u
    exact ⟨B.radius, B.radius_pos, B.constant, B.constant_nonneg, B.estimate⟩
  · let B := (movingRemainderBounds T hδ).positive output x y w u
    exact ⟨B.radius, B.radius_pos, B.constant, B.constant_nonneg, B.estimate⟩

/-- **Uniform over every finite set of matched pairs** of one edge-first datum: one radius, one
constant and one neck threshold. -/
theorem moving_exists_uniform_of_finite
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) (S : Set (BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p))
    (hS : S.Finite) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ N : ℝ,
      ∀ b ∈ S, movingStartAt T b ≤ N ∧ movingEstimateAt T b ρ C := by
  have : Finite S := hS.to_subtype
  obtain ⟨ρ, hρ, C, hC, hP⟩ := exists_uniform_of_finite (fun (b : S) ρ C ↦ movingEstimateAt T b ρ C)
    (fun b ρ C ρ' C' hρ' hC' h ↦ movingEstimateAt_anti T b hρ' hC' h)
    (fun b ↦ movingEstimateAt_of_bounds T hδ b)
  obtain ⟨N, hN⟩ := exists_le_of_finite (fun (b : S) ↦ movingStartAt T b)
  exact ⟨ρ, hρ, C, hC, N, fun b hb ↦ ⟨hN ⟨b, hb⟩, hP ⟨b, hb⟩⟩⟩

/-- **The action for one edge-first datum**: uniform constants and threshold over every finite set
of matched pairs. -/
def MovingUniformOnFinite
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m
      L₀p L₁p Cm Cp) : Prop :=
  ∀ S : Set (BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p), S.Finite →
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ N : ℝ,
      ∀ b ∈ S, movingStartAt T b ≤ N ∧ movingEstimateAt T b ρ C

end RetainedMoving

/-! ## Every required selected continuation problem -/

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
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

local notation "D" => Dart E
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "CFibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "CAmb" => (D → Vec3)
local notation "CFeature" => (ℝ × CobordismFixedBoundaryFeatures CFibre CAmb)
local notation "CJet" => (CFeature × (Point →L[ℝ] CFeature))
local notation "CIncl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "RD" => RemainingDart edge
local notation "MFibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (RD → EuclideanSpace ℝ (Fin 2)))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MFeatureBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => (Point × (ℝ × MFeatureBase))
local notation "MJet" => (MFeature × (Point →L[ℝ] MFeature))
local notation "MIncl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)

-- the instances of the statement (Interfaces.lean), reused so that the types agree syntactically
attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- **The per-pair remainder bounds of the retained data of one required problem** (a `Type`-valued
`match` mirroring `RetainedPaperFrames` branch by branch): for every member, the per-pair bounds
`CompactRemainderBounds` (eight compact constructors) or `MovingRemainderBounds` (`selectedMoving`)
of the retained datum of that member. -/
def PaperRemainderBounds (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Type :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .compactPhysical _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .compactFinal _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactRemainderBounds (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingRemainderBounds (T c)

/-- **(a) Per pair, on THE retained family.** For every required problem (all nine constructors of
`PaperContinuation`), every member, both sides and every matched pair, the remainder bound of the
retained family `retainedPaperFrames … hδ problem`: the named radius and constant of the coefficient
data of that pair's retained family (fixed before the neck length) and the estimate at every neck
length `R ≥ start`. -/
def paperRemainderBounds (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperRemainderBounds hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem) :=
  match problem with
  | .ordinary _ _ _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .compactPhysical _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .compactFinal _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .ordinaryToIncoming _ _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .incomingToOrdinary _ _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .selectedCompact _ _ _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .ordinaryToSelectedIncoming _ _ _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .selectedIncomingToOrdinary _ _ _ _ => fun _ ↦ compactRemainderBounds _ hδ
  | .selectedMoving _ _ _ _ _ _ => fun _ ↦ movingRemainderBounds _ hδ

/-- **The recorded statement for one required problem and its retained data** (a `Prop`-valued
`match` mirroring `RetainedPaperFrames`): for every member, uniform constants and neck threshold
over every finite set of matched pairs (`CompactUniformOnFinite` / `MovingUniformOnFinite`). -/
def PaperNonlinearRemainder (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Prop :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .compactPhysical _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .compactFinal _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactUniformOnFinite (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingUniformOnFinite (T c)

/-- **Action `continuation-maps--breaking-nonlinear-remainder`.** For every weight `δ ≥ 0` (the
index of the retained family; consumers instantiate it at the original retained weight) and EVERY
required selected continuation problem (all nine constructors of `PaperContinuation`), on THE
retained family `retainedPaperFrames … hδ problem` of `continuation-maps--breaking-uniform-frames`:
for every member of the stored family (the selected regular member included) and every finite set
`S` of matched pairs of that member (negative and positive breakings; the finite carrier of allowed
breakings is such a set), there are `ρ > 0`, `C ≥ 0` and a neck threshold `N` such that, for every
pair of `S`, its retained family starts by `N`, and at every neck length `R` from its start on the
closed source ball of radius `ρ` of `StripW1p δ planes 4` lies in the coordinate region of the
retained tube and the remainder `N(x) = F(x) − F(0) − DF(0) x` of the retained section `F`
(`DF(0)` its actual derivative at the centre) satisfies `‖N(x) − N(y)‖ ≤ C (‖x‖ + ‖y‖) ‖x − y‖` on
that ball. No hypothesis beyond the parameters of `PaperContinuation` and `0 ≤ δ`.

**The finite retained breaking carrier.** The record asks for constants "uniform over the finite
retained breaking carrier and neck lengths". The carrier and its finiteness are the Open action
`continuation-maps--breaking-carrier-finite` (an input of the consumers, not of this action), so no
carrier is a Lean object yet. This theorem therefore holds for EVERY finite set `S` of matched pairs:
(a) per pair, `paperRemainderBounds` gives the named radius and constant of each pair's retained
family, fixed before the neck length (`BreakingRemainderBound`); (b) over a finite set they are
combined by a minimum and a maximum. A consumer holding the carrier `S` of a member `b` with
`hS : S.Finite` of a compact problem writes
`compact_exists_uniform_of_finite (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem' b) hδ S hS`
for the branch `problem' = .ordinary Pm Pp s Kf` (and the other compact constructors), and
`moving_exists_uniform_of_finite (… c) hδ S hS` for `.selectedMoving …`; this is literally the
branch of this theorem. -/
theorem paperNonlinearRemainder (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperNonlinearRemainder hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem) := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | compactPhysical i Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | compactFinal i Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | ordinaryToIncoming Pord s Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | incomingToOrdinary Pord s Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | selectedCompact pminus pplus i Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b S hS ↦ compact_exists_uniform_of_finite _ hδ S hS
  | selectedMoving s he p bCyl forward Kf => exact fun c S hS ↦ moving_exists_uniform_of_finite _ hδ S hS

end Paper

end JainFirst.Unconditional.ContinuationBreakingNonlinear
