module

public import JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# The original selected moving branes on both complete source collars

The moving lower track is unchanged globally. On the negative collar and
positive collar its original clock is exactly constant, so the full BraneData
records agree with the original outgoing and incoming presentations. The
upper record is already constant by movingUpperBrane_eq.

These statements cover both directions and every original test window,
including the buffered window used by the selected family. They do not
identify a cylindrical target with the sphere-product target of the separate
compact Gram-transport theorem.

Uncompiled source candidate. No endpoint, frame, weight, readout, or selected
family parameter is replaced.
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

private theorem collar_lowerBrane_congr_profiles
    (P : StripData (sphereProductForm (Dart E))) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : f = g) :
    lowerBrane G φ edge P hf = lowerBrane G φ edge P hg := by
  subst g
  rfl

section Profiles

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (forward : Bool)

/-- The original moving profile agrees with its negative endpoint on the
whole negative real collar, including its finite boundary point. -/
theorem movingProfile_nonpos_eq (s : ℝ) (hs : s ≤ 0) :
    movingProfile W forward (stripParameter s) =
      if forward then W.outgoingProfile else W.incomingProfile := by
  rw [movingProfile, movingBoundaryClock_nonpos forward hs]
  cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]

/-- The original moving profile agrees with its positive endpoint on the
whole positive real collar, including its finite boundary point. -/
theorem movingProfile_one_le_eq (s : ℝ) (hs : 1 ≤ s) :
    movingProfile W forward (stripParameter s) =
      if forward then W.incomingProfile else W.outgoingProfile := by
  rw [movingProfile, movingBoundaryClock_one_le forward hs]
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
/-- The literal original lower BraneData on the negative collar. This is an
equality of its complete record, proved from the original clock and factory,
without changing the track away from the collar. -/
theorem movingLowerBrane_nonpos_eq (s : ℝ) (hs : s ≤ 0) :
    regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
      hRef Up hUp W forward (stripParameter s) =
    if forward then
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1))
    else
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) := by
  let P := originalHeightData hRef Up hUp a (∅, false)
  have hAt :
      regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp W forward (stripParameter s) =
      lowerBrane G φ edge P
        (contDiff_movingProfile_at_boundary W forward (stripParameter s)) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) (stripParameter s)
  have hProfile := movingProfile_nonpos_eq W forward s hs
  cases forward
  · exact hAt.trans (collar_lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W false (stripParameter s))
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) hProfile)
  · exact hAt.trans (collar_lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W true (stripParameter s))
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) hProfile)

omit [Fact (R < 1 / 8)] in
/-- The literal original lower BraneData on the positive collar. Both
comparison directions retain the same original data and embeddings. -/
theorem movingLowerBrane_one_le_eq (s : ℝ) (hs : 1 ≤ s) :
    regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
      hRef Up hUp W forward (stripParameter s) =
    if forward then
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (-W.C - 2))
    else
      lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) := by
  let P := originalHeightData hRef Up hUp a (∅, false)
  have hAt :
      regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp W forward (stripParameter s) =
      lowerBrane G φ edge P
        (contDiff_movingProfile_at_boundary W forward (stripParameter s)) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge P W forward
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) (stripParameter s)
  have hProfile := movingProfile_one_le_eq W forward s hs
  cases forward
  · exact hAt.trans (collar_lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W false (stripParameter s))
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) hProfile)
  · exact hAt.trans (collar_lowerBrane_congr_profiles P
      (contDiff_movingProfile_at_boundary W true (stripParameter s))
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) hProfile)

end CompleteBranes

end JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
