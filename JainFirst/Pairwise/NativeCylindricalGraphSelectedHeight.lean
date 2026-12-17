module

public import JainFirst.Pairwise.NativeCylindricalGraphFiniteChords
public import JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# One common selected height gives the complete finite cylinder generators

The original selector is invoked once, after the lower reference and all
upper reference structures have been prescribed. Its original finite chord
carriers move into the same actual final-time frame. The common lower
support is the actual time-one image of the graph vertex support, independent
of the reference index by equality of the original height flows. The full
incoming and outgoing cylindrical carriers are therefore finite at every
proper stage, for that same selected height and those same reference data.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.V4 GraphTrace NativeInterface.V2
  NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))

/-- The literal time-one image of the original graph vertex support,
using the same height and the fixed base member of the prescribed family. -/
def originalMovedLower (a : Dart E → Vec3) : Set (Dart E → UnitSphere) :=
  chordFinalLower (originalHeightData hRef upper hUpper a (∅, false)) G.vertexConstraint

omit [DecidableEq E] in
/-- All prescribed reference indices have the same actual moved graph
support because their entire original height flows agree. -/
theorem originalMovedLower_eq_finalLower (a : Dart E → Vec3) (i : Finset E × Bool) :
    originalMovedLower G hRef upper hUpper a =
      chordFinalLower (originalHeightData hRef upper hUpper a i) G.vertexConstraint := by
  unfold originalMovedLower chordFinalLower
  have hflow : chordFlow (originalHeightData hRef upper hUpper a (∅, false)) 0 1 =
      chordFlow (originalHeightData hRef upper hUpper a i) 0 1 := by
    funext x
    exact nativeTraceEnds_heightFlow_reference_eq
      (originalReference hRef upper hUpper (∅, false))
      (originalReference hRef upper hUpper i) a 0 1 x
  rw [hflow]

omit [DecidableEq E] in
/-- Finiteness of an original physical height chord carrier transports
to the same final-frame equation and the same common moved lower graph. -/
theorem originalFinalData_finite_chords (a : Dart E → Vec3) (i : Finset E × Bool)
    (U : Set (Dart E → UnitSphere))
    (hFinite : Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
      G.vertexConstraint U)) :
    Finite (HamiltonianChord (originalFinalData hRef upper hUpper a i)
      (originalMovedLower G hRef upper hUpper a) U) := by
  have := hFinite
  rw [originalMovedLower_eq_finalLower G hRef upper hUpper a i]
  exact Finite.of_equiv _
    (chordFinalFrameChordEquiv (originalHeightData hRef upper hUpper a i)
      (sphereProductForm_isSymplectic (Dart E)))

variable (edge : E) {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The original selected upper support is exactly the same enlarged
family member to which the common-height selector applies. -/
theorem originalUpper_eq_endRange (hsmall : R < 1 / 8) (s : Finset E) (i : Fin 3) :
    originalUpper (R := R) edge s i =
      range (nativeTraceEndStageParam hR hsmall edge (endIndex edge s i)) :=
  originalUpper_eq_brane_support edge hsmall s i

/-- Each original final-frame end has a complete finite chord carrier
at the same supplied height whose physical family is finite. -/
theorem selectedHeight_originalEnd_finite (hsmall : R < 1 / 8) (a : Dart E → Vec3)
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
        G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall edge i))))
    (s : Finset E) (i : Fin 3) :
    Finite (HamiltonianChord (originalFinalData hRef upper hUpper a (endIndex edge s i))
      (originalMovedLower G hRef upper hUpper a) (originalUpper (R := R) edge s i)) := by
  apply originalFinalData_finite_chords G hRef upper hUpper a (endIndex edge s i)
  rw [originalUpper_eq_endRange edge hsmall]
  exact hFinite (endIndex edge s i)

/-- The complete original outgoing cylinder carrier is finite at that
same height, using the original moved graph lower support. -/
theorem selectedHeight_outgoing_finite (hsmall : R < 1 / 8) (a : Dart E → Vec3)
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
        G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall edge i))))
    (s : Finset E) :
    Finite (HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
      (cobordismFixedBoundaryLower W.outgoingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))) :=
  outgoingGraphChord_finite edge hRef upper hUpper W s a
    (originalMovedLower G hRef upper hUpper a)
    (selectedHeight_originalEnd_finite G hRef upper hUpper edge hsmall a hFinite s 0)

/-- The complete original incoming cylinder carrier is finite at every
proper stage, for the same height and the same original moved lower graph. -/
theorem selectedHeight_incoming_finite (hsmall : R < 1 / 8) (a : Dart E → Vec3)
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
        G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall edge i))))
    (s : Finset E) (he : edge ∉ s) :
    Finite (HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
      (cobordismFixedBoundaryLower W.incomingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))) :=
  incomingGraphChord_finite edge hRef upper hUpper W s he a
    (originalMovedLower G hRef upper hUpper a)
    (fun i ↦ selectedHeight_originalEnd_finite G hRef upper hUpper edge hsmall a hFinite s i.succ)

variable [Fintype V] (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- One actual selector invocation constructs every original finite
physical end carrier and both complete cylindrical generator carriers at
all proper stages. All prescribed reference structures and the same
common moved lower graph are retained. -/
theorem exists_selectedHeight_all_finite (hsmall : R < 1 / 8) :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints
          (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
          (I₁ := nativeStageModel i.1) (originalHeightData hRef upper hUpper a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR hsmall edge i)) ∧
      (∀ i : Finset E × Bool,
        Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
          G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall edge i)))) ∧
      (∀ s : Finset E, Finite (HamiltonianChord
        (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
        (cobordismFixedBoundaryLower W.outgoingProfile
          (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
        (cobordismFixedBoundaryUpper hR (remainingStage edge s)))) ∧
      (∀ s : Finset E, edge ∉ s → Finite (HamiltonianChord
        (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
        (cobordismFixedBoundaryLower W.incomingProfile
          (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
        (cobordismFixedBoundaryUpper hR (remainingStage edge s)))) := by
  obtain ⟨a, hEnd, hFinite, _, _, _, _⟩ :=
    exists_nativeCylindricalEnds_aligned_references G φ hRef upper hUpper hR hsmall edge
  exact ⟨a, hEnd, hFinite,
    selectedHeight_outgoing_finite G hRef upper hUpper edge W hsmall a hFinite,
    selectedHeight_incoming_finite G hRef upper hUpper edge W hsmall a hFinite⟩

end JainFirst.Pairwise.NativeCylindricalGraph
