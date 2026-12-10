module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks
public import JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
import all JainFirst.Floer.ContinuationCore

/-!
# Composition preglues of the original selected moving comparisons

The middle chord and both components below belong to the exact retained
cylindrical datum and the two supplied opposite comparison members. The
component positions are fixed by their original windows. Coordinates are
chosen once at the same full middle chord, using the retained end certificate.
The resulting map has the actual round-trip boundary, both complete outer
chords, and the literal component formula on each entire comparison window.

No index, relative parameter, new weight, or regularity witness is needed
for this map construction. In particular it applies to the index-zero
components at the original retained weight without changing that weight.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : JainFirst.Analysis.HilbertParameters)
  (forward : Bool)

local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Amb" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel (RemainingDart edge)))
local notation "Track" =>
  NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a
local notation "Upper" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "MiddleChord" =>
  HamiltonianChord A (Track forward chordFinish) Upper
local notation "OuterChord" =>
  HamiltonianChord A (Track forward chordStart) Upper
local notation "MovingModel" =>
  BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))

variable
  (Kleft : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kright : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (cLeft cRight : Λ)

/-- The complete native composition-pair carrier at the displayed outer
full chords. The native convention is input first, output second, so the
left component is z to x and the right component is y to z. -/
abbrev MatchedPair (x y : OuterChord) :=
  Σ z : MiddleChord,
    ContinuationStrip (Kleft.family.data cLeft) (Track forward) (fun _ ↦ Upper) z.val x.val ×
    ContinuationStrip (Kright.family.data cRight) (Track (!forward)) (fun _ ↦ Upper) y.val z.val

variable (he : edge ∉ s)

/-- One actual chord-flow chart at the same intermediate complete chord.
The endpoint nondegeneracy is read from the same retained end family. -/
def selectedCoordinates (z : MiddleChord) :
    ChordFlowCoordinates A (Track forward chordFinish) Upper z.val MovingModel :=
  movingCollarCoordinates G φ edge hR hRef upper hUpper WB a
    (by
      intro i
      have h := (hQ 0 i).2.2.2.2.2.1
      rw [(hQ 0 i).2.2.2.2.1] at h
      exact h)
    A (retainedData_hamiltonian_zero hQ W s p b)
    s he forward chordFinish forward
    (track_finish_eq G φ edge hR hRef upper hUpper WB a forward Kleft.lower_positive_collar) z

-- Keep captured section variables explicit in variable-command types.
variable (x y : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)))


/-- The literal native composition preglue. The same selected chart and
the same two components are used at every neck. -/
def selectedPreglue (q : MatchedPair hQ W s p b forward Kleft Kright cLeft cRight x y) (τ : ℝ) : C(ChordInterval × ChordInterval, Amb) :=
  compositionPreglue (selectedCoordinates hQ W s p b forward Kleft he q.1)
    q.2.1.map q.2.2.map τ


/-- Full physical-map contract on the actual original moving round trip.
Its two window identities use the original component coordinates r in [0,1]. -/
structure SelectedPreglueAt (q : MatchedPair hQ W s p b forward Kleft Kright cLeft cRight x y) (τ : ℝ) : Prop where
  generic : CompositionPreglueAt (selectedCoordinates hQ W s p b forward Kleft he q.1) q.2.1.map q.2.2.map τ
  atLower : ∀ r,
    selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ (r, chordStart) ∈
      NativeRelativeContinuationMoving.lowerTrack G edge hRef upper hUpper WB a forward τ r
  atUpper : ∀ r, selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ (r, chordFinish) ∈ Upper
  atOutput : ∀ t, selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ (chordStart, t) = x.val t
  atInput : ∀ t, selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ (chordFinish, t) = y.val t
  left_window : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    stripMap (selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ) (r - τ, t) = stripMap q.2.1.map (r, t)
  right_window : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    stripMap (selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ) (r + τ, t) = stripMap q.2.2.map (r, t)

/-- The constructed generic map has the original full boundary, both
outer ends and both complete comparison windows. -/
theorem selectedPreglueAt_of_generic (q : MatchedPair hQ W s p b forward Kleft Kright cLeft cRight x y) {τ : ℝ} (hτ : 2 ≤ τ)
    (h : CompositionPreglueAt (selectedCoordinates hQ W s p b forward Kleft he q.1) q.2.1.map q.2.2.map τ) :
    SelectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he x y q τ := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.atLower (movingCompositionTracks G edge hRef upper hUpper WB a forward hτ)
      q.2.1.atLower q.2.2.atLower
  · exact h.atUpper q.2.1.atUpper q.2.2.atUpper
  · intro t
    exact (h.atOutput t).trans (q.2.1.atOutput t)
  · intro t
    exact (h.atInput t).trans (q.2.2.atInput t)
  · intro r hr t ht
    have hz : (r - τ, t) ∈ Floer.closedStrip := ht
    have hl : (r - τ, t).1 ≤ (-1 : ℝ) := by
      dsimp only
      linarith [hr.2]
    change stripMap (compositionPreglue (selectedCoordinates hQ W s p b forward Kleft he q.1) q.2.1.map q.2.2.map τ) (r - τ, t) = _
    rw [h.left_formula (r - τ, t) hz hl]
    congr 1
    exact Prod.ext (sub_add_cancel r τ) (add_zero t)
  · intro r hr t ht
    have hz : (r + τ, t) ∈ Floer.closedStrip := ht
    have hr' : (1 : ℝ) ≤ (r + τ, t).1 := by
      dsimp only
      linarith [hr.1]
    change stripMap (compositionPreglue (selectedCoordinates hQ W s p b forward Kleft he q.1) q.2.1.map q.2.2.map τ) (r + τ, t) = _
    rw [h.right_formula (r + τ, t) hz hr']
    congr 1
    exact Prod.ext (add_sub_cancel_right r τ) (sub_zero t)

/-- Every original matched pair has its literal preglue for all large
necks, without selecting another component, endpoint or datum. -/
theorem exists_selectedPreglueAt (q : MatchedPair hQ W s p b forward Kleft Kright cLeft cRight x y) :
    ∃ τ₀ : ℝ, 2 ≤ τ₀ ∧ ∀ τ ≥ τ₀,
      SelectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he x y q τ := by
  obtain ⟨τ₀, hτ₀, h⟩ := exists_compositionPreglueAt
    (selectedCoordinates hQ W s p b forward Kleft he q.1) q.2.1.map q.2.2.map q.2.1.smooth q.2.2.smooth
    q.2.1.atInput q.2.2.atOutput
  exact ⟨τ₀, hτ₀, fun τ hτ ↦ selectedPreglueAt_of_generic
    hQ W s p b forward Kleft Kright cLeft cRight he x y q
    (hτ₀.trans hτ) (h τ hτ)⟩

end JainFirst.Unconditional.HomotopyCompositionPreglue
