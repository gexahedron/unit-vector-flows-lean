module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents

/-!
# The literal complete branes at the selected moving endpoints

These equalities identify the actual moving BraneData records with their
original outgoing/incoming embedded records. They retain the original
height datum and every embedding/tangent field. They are a first attachment
for the autonomous endpoint operator; no directional inverse is asserted here.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedMovingEndpointBranes

open Floer Floer.V4 NativeInterface.V2 GraphTrace
  CylindricalGraphBraneAttachment NativeCylindricalReindex
  NativeCylindricalSelectedComparison NativeSelectedContinuationRegularity
  NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}

private theorem lowerBrane_congr_profiles
    (P : StripData (sphereProductForm (Dart E))) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : f = g) :
    lowerBrane G φ edge P hf = lowerBrane G φ edge P hg := by
  subst g
  rfl

section Profiles

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (forward : Bool)

/-- The negative source endpoint uses outgoing for the forward family
and incoming for the reverse family. -/
theorem movingProfile_start_eq :
    movingProfile W forward chordStart =
      if forward then W.outgoingProfile else W.incomingProfile := by
  rw [movingProfile, movingBoundaryClock_chordStart]
  cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]

/-- The positive source endpoint has the opposite original profile. -/
theorem movingProfile_finish_eq :
    movingProfile W forward chordFinish =
      if forward then W.incomingProfile else W.outgoingProfile := by
  rw [movingProfile, movingBoundaryClock_chordFinish]
  cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]

end Profiles

section CompleteBranes

variable
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  {a : Dart E → Vec3}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

omit [Fact (R < 1 / 8)] in
/-- Complete lower-brane identity at the negative endpoint, including the
same native embedding and all the tangent data carried by BraneData. -/
theorem movingLowerBrane_start_eq :
    regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
      hRef Up hUp W forward chordStart =
    if forward then
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1))
    else
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) := by
  let P := originalHeightData hRef Up hUp a (∅, false)
  have hAt :
      regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp W forward chordStart =
      lowerBrane G φ edge P
        (contDiff_movingProfile_at_boundary W forward chordStart) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) chordStart
  have hProfile := movingProfile_start_eq W forward
  cases forward
  · exact hAt.trans (lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W false chordStart)
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) hProfile)
  · exact hAt.trans (lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W true chordStart)
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) hProfile)

omit [Fact (R < 1 / 8)] in
/-- Complete lower-brane identity at the positive endpoint, with the same
original datum and the reversed incoming/outgoing profile assignment. -/
theorem movingLowerBrane_finish_eq :
    regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
      hRef Up hUp W forward chordFinish =
    if forward then
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (-W.C - 2))
    else
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) := by
  let P := originalHeightData hRef Up hUp a (∅, false)
  have hAt :
      regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp W forward chordFinish =
      lowerBrane G φ edge P
        (contDiff_movingProfile_at_boundary W forward chordFinish) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) chordFinish
  have hProfile := movingProfile_finish_eq W forward
  cases forward
  · exact hAt.trans (lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W false chordFinish)
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) hProfile)
  · exact hAt.trans (lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W true chordFinish)
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) hProfile)

/-- The upper moving brane is the full original fixed brane at every
compactified source coordinate, hence at both original endpoints. -/
theorem movingUpperBrane_eq (s : Finset E) (c : ChordInterval) :
    regularityMovingUpperBrane (edge := edge) W s forward c =
      upperBrane edge hR s :=
  gaugeImage_upper_eq_upper edge W forward s c

end CompleteBranes

end JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
