module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase

/-!
# Physical reference data for all nine original paper continuation problems

Every supplied value of the original RetainedPaperFrames type admits
physical reference data for every stored member, both breaking signs,
and every matched nonstationary autonomous component. The data are built
inside the supplied compact or moving frame family, with its original
weight, endpoint paths, boundary tracks, trace spaces and full tube
radius. No replacement retained family is selected.

This is the reference-data attachment. Exact later-neck phase pullback
and dual-norm continuity use the separate methods of CompactPhase and
MovingPhase, whose readout and feature certificates must concern this
same supplied family.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

attribute [local instance] assemblyJetProper
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Reference data for every originally allowed compact breaking,
within the exact supplied retained families on both sides. -/
structure RetainedCompactPhysicalReferences
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) where
  negative : ∀ (input : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    u.Nonstationary → NegativeCompactPhase (T.negative input x y w u)
  positive : ∀ (output : C(ChordInterval, D → UnitSphere))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    u.Nonstationary → PositiveCompactPhase (T.positive output x y w u)

/-- Choose only the physical references. The retained frame value
supplied as the argument remains literally fixed. -/
def retainedCompactPhysicalReferences
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : RetainedCompactPhysicalReferences T where
  negative input x y w u hu :=
    Classical.choice (nonempty_negativeCompactPhase (T.negative input x y w u) hu)
  positive output x y w u hu :=
    Classical.choice (nonempty_positiveCompactPhase (T.positive output x y w u) hu)

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The same reference-data contract for the literal moving family,
including the original direction Bool and the full physical target. -/
structure RetainedMovingPhysicalReferences
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) where
  negative : ∀ (input : C(ChordInterval, Target))
    (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    u.Nonstationary → NegativeMovingPhase (T.negative input x y w u)
  positive : ∀ (output : C(ChordInterval, Target))
    (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    u.Nonstationary → PositiveMovingPhase (T.positive output x y w u)

/-- The original moving frames, planar gauge and source models are
unchanged when these references are chosen. -/
def retainedMovingPhysicalReferences
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : RetainedMovingPhysicalReferences T where
  negative input x y w u hu :=
    Classical.choice (nonempty_negativeMovingPhase (T.negative input x y w u) hu)
  positive output x y w u hu :=
    Classical.choice (nonempty_positiveMovingPhase (T.positive output x y w u) hu)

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

-- Reuse the same instances as the original paper statement and retained type.
attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- Reference data for the exact supplied original paper-family value.
The nine branches mirror RetainedPaperFrames, including every stored
member and the original compact/moving distinction. -/
def PaperPhysicalReferences (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Type :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, RetainedCompactPhysicalReferences (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, RetainedMovingPhysicalReferences (T c)

/-- Construct the physical references for all nine original cases
from any supplied retained value. This does not reselect that value. -/
def paperPhysicalReferences (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperPhysicalReferences hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | compactPhysical i Kf => exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | compactFinal i Kf => exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | incomingToOrdinary Pord s Kf => exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | selectedCompact pminus pplus i Kf => exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact fun b ↦ retainedCompactPhysicalReferences (T b)
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ retainedMovingPhysicalReferences (T c)

/-- Every supplied original retained paper-family value has the stated
reference data. Nonstationarity is required only for the autonomous
component inside each originally matched breaking. -/
theorem nonempty_paperPhysicalReferences (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    Nonempty (PaperPhysicalReferences hQ W ordinaryAxes F aL δ problem T) :=
  ⟨paperPhysicalReferences hQ W ordinaryAxes F aL δ problem T⟩

end Paper

end JainFirst.Unconditional.ContinuationPhysicalPhase

