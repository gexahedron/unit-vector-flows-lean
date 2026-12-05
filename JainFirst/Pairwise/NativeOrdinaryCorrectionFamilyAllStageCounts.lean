module

public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyCounts
public import JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages

/-!
# Actual complete counts at every stage of the same original family

The original local packet already proves finiteness of the complete base
fibres. Together with the proved proper-stage finiteness of the retained
regular member, this gives canonical native counts at every stage of the
same ordinary family. The datum, full carriers and integral exponents are
unchanged. No additional selector, finite-carrier premise or base retained
inverse is required for this finite-count construction.

At every nonempty stage these counts agree with the previously constructed
proper-stage counts. This agreement precedes any coefficient field or
choice of edge units.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity NativeSelectedStageCompactness NativeBaseStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
  (hRegular : RetainedRegular G φ P hw)
  (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
  (stage : Finset E)

/-- Canonical native counts on the whole original carriers at every stage.
The base finiteness comes from the same original local packet, and the
proper-stage finiteness from the retained regularity of this member. -/
def originalPacket_retainedRegular_stageCounts : StageCounts G stage :=
  canonicalStageCounts G φ stage (P.data stage)
    (@Fintype.ofFinite _ (chordFiniteness G φ axes F aL P stage))
    (fun input output ↦ @Fintype.ofFinite _
      (originalPacket_retainedRegular_allStage_isolated_finite G φ P hw hRegular hPacket
        stage input output))

/-- Every count datum is literally the same retained member's datum. -/
@[simp] theorem originalPacket_retainedRegular_stageCounts_datum :
    (originalPacket_retainedRegular_stageCounts G φ P hw hRegular hPacket stage).datum =
      P.data stage := rfl

/-- Every original isolated quotient retains its native integral graph
exponent, including at the empty stage. -/
@[simp] theorem originalPacket_retainedRegular_stageCounts_exponent
    {input output : mixedStageChord G (P.data stage) stage}
    (u : IsolatedStrip input output) :
    (originalPacket_retainedRegular_stageCounts G φ P hw hRegular hPacket stage).exponent u =
      stageIsolatedExponent G φ u := rfl

/-- The all-stage construction agrees with the original proper-stage
construction on the entire native carrier, before selecting coefficient
units. Their finiteness proofs are propositionally irrelevant. -/
theorem originalPacket_retainedRegular_stageCounts_eq_proper (hs : stage ≠ ∅) :
    originalPacket_retainedRegular_stageCounts G φ P hw hRegular hPacket stage =
      retainedRegular_properStageCounts G φ P hw hRegular stage hs := rfl

end JainFirst.Pairwise.NativeRestoredStage
