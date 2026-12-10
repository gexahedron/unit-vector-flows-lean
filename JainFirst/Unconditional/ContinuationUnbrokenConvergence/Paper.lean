module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Compact
public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Cylindrical
public import JainFirst.Unconditional.ContinuationChordMatching.Paper

/-!
# Whole-square convergence for all nine original continuation constructors

Every member of each stored paper family has the topological unbroken
convergence property.  The caller supplies its original zero-centre
refinement, concentration-free completed central level, matched full
endpoints, and residual-window clause.  The conclusion preserves that
literal central map and that exact subsequence.

The existing endpoint completion and finiteness theorems discharge the
remaining data for the eight compact constructors and the selected moving
constructor, in both moving directions.  This file does not assert
preservation of the retained Fredholm index; that obligation is separate.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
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
set_option linter.unusedSectionVars false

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
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : Λ)

/-- The original compactified-map convergence conclusion for every
supplied central-only matched extraction, at every member of the paper
problem's original family. -/
def PaperUnbrokenConverges (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary _ _ s Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint (edgeStage s)
  | .compactPhysical i Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint (Y i).support
  | .compactFinal i Kf => ∀ b, CompactUnbrokenConverges Kf b
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
  | .ordinaryToIncoming _ s Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint
      (Y (s, false)).support
  | .incomingToOrdinary _ s Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedCompact _ _ i Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint (Y i).support
  | .ordinaryToSelectedIncoming _ s _ Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedIncomingToOrdinary _ s _ Kf => ∀ b, CompactUnbrokenConverges Kf b G.vertexConstraint
      (Y (s, false)).support
  | .selectedMoving s _ p b _ Kf => ∀ c, CylindricalUnbrokenConverges hQ W s p b Kf c

/-- All nine original paper constructors satisfy the whole-square
unbroken convergence statement with their actual data and full endpoints.
There is no extra escaping-limit or uniform-tail hypothesis on a caller. -/
theorem paperUnbrokenConverges (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperUnbrokenConverges hQ W ordinaryAxes F aL problem := by
  have hvtx := compact_removal_branes_vertex G φ
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx (compact_removal_branes_ordinary_upper s)
        (ordinary_autonomous Pm s) (ordinary_autonomous Pp s)
        (chordFiniteness G φ ordinaryAxes F aL Pm s) (chordFiniteness G φ ordinaryAxes F aL Pp s)
  | compactPhysical i Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx (compact_removal_branes_image_upper edge hR i)
        (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
        (cylCompact_autonomous (Physical i) i (physicalEnd_of_hQ hQ i))
        (physical_chords_finite hQ i) (physical_chords_finite hQ i)
  | compactFinal i Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b (compact_removal_branes_final_vertex G φ (Physical i))
        (compact_removal_branes_image_upper edge hR i)
        (final_autonomous hQ i) (final_autonomous hQ i)
        (final_chords_finite hQ i) (final_chords_finite hQ i)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (ordinary_autonomous_incoming P s)
        (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
        (ordinary_chords_finite_incoming P s) (physical_chords_finite hQ (s, false))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (cylCompact_autonomous (Physical (s, false)) (s, false) (physicalEnd_of_hQ hQ (s, false)))
        (ordinary_autonomous_incoming P s)
        (physical_chords_finite hQ (s, false)) (ordinary_chords_finite_incoming P s)
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx (compact_removal_branes_image_upper edge hR i)
        (cylCompact_autonomous (Q.data pminus i) i (hQ pminus i).2.2.2.2.2.1)
        (cylCompact_autonomous (Q.data pplus i) i (hQ pplus i).2.2.2.2.2.1)
        (selected_chords_finite hQ pminus i) (selected_chords_finite hQ pplus i)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (ordinary_autonomous_incoming P s)
        (cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (ordinary_chords_finite_incoming P s) (selected_chords_finite hQ p (s, false))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactUnbrokenConverges Kf b hvtx
        (compact_removal_branes_image_upper edge hR (s, false))
        (cylCompact_autonomous (Q.data p (s, false)) (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (ordinary_autonomous_incoming P s)
        (selected_chords_finite hQ p (s, false)) (ordinary_chords_finite_incoming P s)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ cylindricalUnbrokenConverges hQ W s p b Kf c he
        (selectedMoving_autonomous hQ W s he p b forward Kf)

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
