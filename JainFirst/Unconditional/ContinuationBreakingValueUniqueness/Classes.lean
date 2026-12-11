module

public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Uniform value uniqueness on the original compact and moving carriers

Both breaking signs use their supplied frame, phase, inverse and correction.
Finite uniformity only takes a smaller positive tolerance and a later threshold;
it never selects new sections or changes any source or target norm.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingValueUniqueness

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ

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

/-- The supplied correction data at the literal retained breaking. -/
def CompactSuppliedAt
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : Type :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ =>
      SuppliedCorrections (T.negative input x y w u).toBreakingFrameFamily
  | .inr ⟨output, x, y, w, u⟩ =>
      SuppliedCorrections (T.positive output x y w u).toBreakingFrameFamily

/-- The threshold belonging to that same supplied correction. -/
def compactCorrectionThreshold
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : CompactSuppliedAt T b → ℝ :=
  match b with
  | .inl ⟨_, _, _, _, _⟩ => fun S ↦ S.threshold
  | .inr ⟨_, _, _, _, _⟩ => fun S ↦ S.threshold

/-- The exact physical-slice conclusion on either original breaking sign. -/
def CompactValueUniqueAfter
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : CompactSuppliedAt T b → ℝ → ℝ → Prop :=
  match b with
  | .inl ⟨_, _, _, _, _⟩ => fun S ν N ↦ ValueUniqueAfter S ν N
  | .inr ⟨_, _, _, _, _⟩ => fun S ν N ↦ ValueUniqueAfter S ν N

/-- Per-breaking uniqueness on the supplied data; no new family is chosen. -/
theorem compact_exists_value_uniqueness
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : CompactSuppliedAt T b) (hδ : 0 ≤ δ) :
    ∃ ν > (0 : ℝ), ∃ N ≥ compactCorrectionThreshold T b S,
      CompactValueUniqueAfter T b S ν N := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact exists_value_uniqueness S hδ
  · exact exists_value_uniqueness S hδ

/-- Monotonicity changes constants only. -/
theorem compact_value_unique_mono
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : CompactSuppliedAt T b)
    {ν N ν' N' : ℝ} (h : CompactValueUniqueAfter T b S ν N)
    (hν : ν' ≤ ν) (hN : N ≤ N') : CompactValueUniqueAfter T b S ν' N' := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact ValueUniqueAfter.mono h hν hN
  · exact ValueUniqueAfter.mono h hν hN

/-- One positive tolerance and threshold on any finite original carrier.
The correction at each member is supplied before these constants. -/
def CompactFiniteValueUniqueness
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  ∀ (carrier : Finset (BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p))
    (S : ∀ b : carrier, CompactSuppliedAt T b.val),
    ∃ ν > (0 : ℝ), ∃ N : ℝ, ∀ b : carrier,
      compactCorrectionThreshold T b.val (S b) ≤ N ∧
      CompactValueUniqueAfter T b.val (S b) ν N

/-- Finite uniformity for all supplied corrections of a retained datum. -/
theorem compactFiniteValueUniqueness
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) :
    CompactFiniteValueUniqueness T := by
  intro carrier S
  exact exists_common_constants
    (fun b : carrier ↦ compactCorrectionThreshold T b.val (S b))
    (fun b ν N ↦ CompactValueUniqueAfter T b.val (S b) ν N)
    (fun b ν N ν' N' hν hN h ↦ compact_value_unique_mono T b.val (S b) h hν hN)
    (fun b ↦ compact_exists_value_uniqueness T b.val (S b) hδ)

end RetainedCompact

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

/-- The supplied correction data at the literal retained breaking. -/
def MovingSuppliedAt
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : Type :=
  match b with
  | .inl ⟨input, x, y, w, u⟩ =>
      SuppliedCorrections (T.negative input x y w u).toBreakingFrameFamily
  | .inr ⟨output, x, y, w, u⟩ =>
      SuppliedCorrections (T.positive output x y w u).toBreakingFrameFamily

/-- The threshold belonging to that same supplied correction. -/
def movingCorrectionThreshold
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : MovingSuppliedAt T b → ℝ :=
  match b with
  | .inl ⟨_, _, _, _, _⟩ => fun S ↦ S.threshold
  | .inr ⟨_, _, _, _, _⟩ => fun S ↦ S.threshold

/-- The exact physical-slice conclusion on either original breaking sign. -/
def MovingValueUniqueAfter
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) : MovingSuppliedAt T b → ℝ → ℝ → Prop :=
  match b with
  | .inl ⟨_, _, _, _, _⟩ => fun S ν N ↦ ValueUniqueAfter S ν N
  | .inr ⟨_, _, _, _, _⟩ => fun S ν N ↦ ValueUniqueAfter S ν N

/-- Per-breaking uniqueness on the supplied data; no new family is chosen. -/
theorem moving_exists_value_uniqueness
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : MovingSuppliedAt T b) (hδ : 0 ≤ δ) :
    ∃ ν > (0 : ℝ), ∃ N ≥ movingCorrectionThreshold T b S,
      MovingValueUniqueAfter T b S ν N := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact exists_value_uniqueness S hδ
  · exact exists_value_uniqueness S hδ

/-- Monotonicity changes constants only. -/
theorem moving_value_unique_mono
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (b : BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : MovingSuppliedAt T b)
    {ν N ν' N' : ℝ} (h : MovingValueUniqueAfter T b S ν N)
    (hν : ν' ≤ ν) (hN : N ≤ N') : MovingValueUniqueAfter T b S ν' N' := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · exact ValueUniqueAfter.mono h hν hN
  · exact ValueUniqueAfter.mono h hν hN

/-- One positive tolerance and threshold on any finite original carrier.
The correction at each member is supplied before these constants. -/
def MovingFiniteValueUniqueness
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  ∀ (carrier : Finset (BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p))
    (S : ∀ b : carrier, MovingSuppliedAt T b.val),
    ∃ ν > (0 : ℝ), ∃ N : ℝ, ∀ b : carrier,
      movingCorrectionThreshold T b.val (S b) ≤ N ∧
      MovingValueUniqueAfter T b.val (S b) ν N

/-- Finite uniformity for all supplied corrections of a retained datum. -/
theorem movingFiniteValueUniqueness
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) :
    MovingFiniteValueUniqueness T := by
  intro carrier S
  exact exists_common_constants
    (fun b : carrier ↦ movingCorrectionThreshold T b.val (S b))
    (fun b ν N ↦ MovingValueUniqueAfter T b.val (S b) ν N)
    (fun b ν N ν' N' hν hN h ↦ moving_value_unique_mono T b.val (S b) h hν hN)
    (fun b ↦ moving_exists_value_uniqueness T b.val (S b) hδ)

end RetainedMoving

end JainFirst.Unconditional.ContinuationBreakingValueUniqueness
