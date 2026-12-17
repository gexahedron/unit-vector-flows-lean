module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl
public import JainFirst.Unconditional.ContinuationChordMatching.Paper

/-!
# Whole-neck confinement for every original paper continuation family

All nine constructors use the stored family and every original member.
The compactness, endpoint completion and finite-chord facts are supplied by
the existing geometric producers.  The conclusions retain the supplied
two component readings and their centres, including the empty ordinary
stage and either moving direction.  No analytic confinement premise remains.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)

/-- Both-sign native confinement of every two-level reading of each
member of the original required continuation problem. -/
def PaperBreakingConfinement (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary _ _ s Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint (edgeStage s)
  | .compactPhysical i Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint (Y i).support
  | .compactFinal i Kf => ∀ b, CompactBreakingConfinement Kf b
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
  | .ordinaryToIncoming _ s Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint
      (Y (s, false)).support
  | .incomingToOrdinary _ s Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedCompact _ _ i Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint (Y i).support
  | .ordinaryToSelectedIncoming _ s _ Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedIncomingToOrdinary _ s _ Kf => ∀ b, CompactBreakingConfinement Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedMoving s _ p b _ Kf => ∀ c, MovingBreakingConfinement hQ W s p b Kf c

/-- Every original paper constructor supplies the native confinement
used to compare its normalized breakings with its retained preglues.
All existing selections, boundary labels and complete chords are fixed. -/
theorem paperBreakingConfinement (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingConfinement hQ W ordinaryAxes F aL problem := by
  have hvtx := compact_removal_branes_vertex G φ
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx (compact_removal_branes_ordinary_upper s)
        (ordinary_autonomous Pm s) (ordinary_autonomous Pp s)
        (chordFiniteness G φ ordinaryAxes F aL Pm s) (chordFiniteness G φ ordinaryAxes F aL Pp s)
  | compactPhysical i Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx (compact_removal_branes_image_upper edge hR i)
        (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
        (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
        (physical_chords_finite hQ i) (physical_chords_finite hQ i)
  | compactFinal i Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b
        (compact_removal_branes_final_vertex G φ (Physical i))
        (compact_removal_branes_image_upper edge hR i)
        (final_autonomous hQ i) (final_autonomous hQ i)
        (final_chords_finite hQ i) (final_chords_finite hQ i)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (ordinary_autonomous_incoming P s)
        (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
        (ordinary_chords_finite_incoming P s) (physical_chords_finite hQ (s, false))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
        (ordinary_autonomous_incoming P s)
        (physical_chords_finite hQ (s, false)) (ordinary_chords_finite_incoming P s)
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx (compact_removal_branes_image_upper edge hR i)
        (cylCompact_autonomous (Q.data pminus i) i (hQ pminus i).2.2.2.2.2.1)
        (cylCompact_autonomous (Q.data pplus i) i (hQ pplus i).2.2.2.2.2.1)
        (selected_chords_finite hQ pminus i) (selected_chords_finite hQ pplus i)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (ordinary_autonomous_incoming P s)
        (cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (ordinary_chords_finite_incoming P s) (selected_chords_finite hQ p (s, false))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactBreakingConfinement Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (ordinary_autonomous_incoming P s)
        (selected_chords_finite hQ p (s, false)) (ordinary_chords_finite_incoming P s)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ movingBreakingConfinement hQ W s p b Kf c he
        (selectedMoving_autonomous hQ W s he p b forward Kf)

end JainFirst.Unconditional.ContinuationPreglueCloseness
