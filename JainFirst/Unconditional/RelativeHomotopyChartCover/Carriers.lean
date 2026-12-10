module

public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Unconditional.CylindricalEndData.Boundary.Structures
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Families

/-!
# Finite original problem tags for the relative chart cover

These are the actual complete ordered endpoint pairs, with the original
stage, direction and selected data retained. No strip set is assumed finite.
The ordinary carrier includes the empty stage. The moving round trip uses
two endpoints from the same starting-graph carrier, in each direction and
every proper stage, including the empty stage.

The resulting finite index types can be used in the countable required-
problem theorem, and finite sums retain any finite list of the supplied
comparison problems. None of the selected member parameters is re-chosen.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Floer.V4 Analysis JainFirst.Pairwise NativeInterface.V2
  Unconditional.OrdinaryStage Unconditional.CylindricalEndData
  NativeCylindricalOriginalEnds NativeCylindricalGraph NativeCylindricalReindex
  CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000

local notation "Λ" => HilbertParameters

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (axes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
  (P : OrdinaryStageFamily G φ axes F aL)

/-- Every ordinary stage and ordered pair of full native chords, including
the empty and final stages, form one finite original problem carrier. -/
theorem ordinary_fullPairs_finite :
    Finite (Σ s : Finset E,
      HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s) ×
      HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)) := by
  let : ∀ s : Finset E, Finite
      (HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)) :=
    fun s ↦ chordFiniteness G φ axes F aL P s
  infer_instance

/-- The actual final-frame complete chords have the same finite carrier
via the original Hamiltonian chord-flow equivalence. -/
theorem ordinary_finalFrame_fullPairs_finite :
    Finite (Σ s : Finset E,
      HamiltonianChord
        (chordFinalFrameData (P.data s) (sphereProductForm_isSymplectic (Dart E)))
        (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s) ×
      HamiltonianChord
        (chordFinalFrameData (P.data s) (sphereProductForm_isSymplectic (Dart E)))
        (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s)) := by
  let : ∀ s : Finset E, Finite
      (HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)) :=
    fun s ↦ chordFiniteness G φ axes F aL P s
  let : ∀ s : Finset E, Finite (HamiltonianChord
      (chordFinalFrameData (P.data s) (sphereProductForm_isSymplectic (Dart E)))
      (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s)) :=
    fun s ↦ Finite.of_equiv _
      (chordFinalFrameChordEquiv (P.data s) (sphereProductForm_isSymplectic (Dart E)))
  infer_instance

end Ordinary

section Ends

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {Up : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef Up hUp a U}
  (hQ : EndMembers G φ edge hRef Up hUp hR a U Q) (p : Λ)

include hQ in
/-- Full physical isolated-end chord pairs at one retained member, over
all original end indices, are finite by that member's own certificate. -/
theorem retainedEnd_fullPairs_finite :
    Finite (Σ i : Finset E × Bool,
      EndChord G edge hR (Q.data p i) i × EndChord G edge hR (Q.data p i) i) := by
  let : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (Q.data p i) i) :=
    fun i ↦ (hQ p i).2.2.2.2.2.2.1
  infer_instance

include hQ in
/-- The final-frame counterparts keep the actual original end brane and
are finite by the same full chord-flow equivalence. -/
theorem retainedEnd_finalFrame_fullPairs_finite :
    Finite (Σ i : Finset E × Bool,
      HamiltonianChord
        (chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E)))
        (chordFinalLower (Q.data p i) G.vertexConstraint)
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ×
      HamiltonianChord
        (chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E)))
        (chordFinalLower (Q.data p i) G.vertexConstraint)
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))) := by
  let : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (Q.data p i) i) :=
    fun i ↦ (hQ p i).2.2.2.2.2.2.1
  let : ∀ i : Finset E × Bool, Finite (HamiltonianChord
      (chordFinalFrameData (Q.data p i) (sphereProductForm_isSymplectic (Dart E)))
      (chordFinalLower (Q.data p i) G.vertexConstraint)
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))) :=
    fun i ↦ Finite.of_equiv _
      (chordFinalFrameChordEquiv (Q.data p i) (sphereProductForm_isSymplectic (Dart E)))
  infer_instance

end Ends

section Moving

open Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (p : Λ) (b : Finset E → Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Stage" => {s : Finset E // edge ∉ s}

/-- Both endpoints of an actual moving round trip lie on its original
starting graph. Every proper stage and both directions are retained. -/
theorem movingRoundTrip_fullPairs_finite :
    Finite (Σ s : Stage, Σ d : Bool,
      HamiltonianChord (retainedData hQ W p s.val (b s.val))
        (NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a d chordStart) (upperBrane edge hR s.val).support ×
      HamiltonianChord (retainedData hQ W p s.val (b s.val))
        (NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a d chordStart) (upperBrane edge hR s.val).support) := by
  let : ∀ s : Stage, ∀ d : Bool,
      Finite (HamiltonianChord (retainedData hQ W p s.val (b s.val))
        (NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a d chordStart) (upperBrane edge hR s.val).support) :=
    fun s d ↦ by
      have hProfile : NativeCylindricalSelectedComparison.movingProfile WB d chordStart =
          if d then (WB).outgoingProfile else (WB).incomingProfile := by
        rw [NativeCylindricalSelectedComparison.movingProfile,
          NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart]
        cases d <;> funext x <;> simp [PlanarGraphContinuation.height]
      rw [upperBrane_support edge hR s.val]
      change Finite (HamiltonianChord (retainedData hQ W p s.val (b s.val))
        (cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile WB d chordStart)
          (compactSupport edge (originalMovedLower G hRef Up hUp a)))
        (cobordismFixedBoundaryUpper hR (remainingStage edge s.val)))
      rw [hProfile]
      cases d
      · exact retainedData_incoming_chords_finite hQ W s.val p (b s.val) s.property
      · exact retainedData_outgoing_chords_finite hQ W s.val p (b s.val)
  infer_instance

end Moving

end JainFirst.Unconditional.RelativeHomotopyChartCover
