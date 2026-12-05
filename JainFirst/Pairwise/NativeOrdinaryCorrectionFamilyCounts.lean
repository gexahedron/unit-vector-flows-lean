module

public import JainFirst.Pairwise.NativeSelectedStageCompactnessFiniteness
public import JainFirst.Pairwise.NativeGraphModuli
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness

/-!
# Actual complete proper-stage counts of the retained regular member

The chord carriers and whole original isolated fibres are finite by proved
theorems. This constructs their canonical native counts for the same member
and weight, without supplying either finite carrier separately. The datum
and integral exponents are exactly the original ones. Coefficient fields,
edge weights and any gluing family are chosen later.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity NativeSelectedStageCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ)
  (hRegular : RetainedRegular G φ P hw)
  (stage : Finset E) (hs : stage ≠ ∅)

/-- Canonical native counts on the whole original proper-stage carriers.
No finite-subcarrier selection, energy cutoff or independent datum is used. -/
def retainedRegular_properStageCounts : StageCounts G stage :=
  canonicalStageCounts G φ stage (P.data stage)
    (@Fintype.ofFinite _ (chordFiniteness G φ axes F aL P stage))
    (fun input output ↦ @Fintype.ofFinite _
      (retainedRegular_selectedStage_isolated_finite G φ P hw hRegular hs input output))

/-- The constructed count datum is literally the retained member. -/
@[simp] theorem retainedRegular_properStageCounts_datum :
    (retainedRegular_properStageCounts G φ P hw hRegular stage hs).datum = P.data stage := rfl

/-- Every coefficient exponent is the original isolated quotient's
integral graph exponent, before any coefficient units are supplied. -/
@[simp] theorem retainedRegular_properStageCounts_exponent
    {input output : mixedStageChord G (P.data stage) stage}
    (u : IsolatedStrip input output) :
    (retainedRegular_properStageCounts G φ P hw hRegular stage hs).exponent u =
      stageIsolatedExponent G φ u := rfl

end JainFirst.Pairwise.NativeRestoredStage
