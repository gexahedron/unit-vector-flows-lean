module

public import JainFirst.Pairwise.NativeSelectedStageCompactnessFiniteness
public import JainFirst.Pairwise.NativeBaseStageRetainedFiniteness

/-!
# Whole original isolated fibres at every stage of the same family

For a proper stage, actual original retained-index compactness gives whole
isolated-fibre finiteness. At the empty stage, the unchanged protected base
datum is the vertex product of the original local packet, whose complete
native isolated fibres are already finite. The original product quotient
theorem transfers exactly that finiteness. No new family, local selector,
weight, energy cutoff or subcarrier is chosen.

The base case does not claim a new retained base operator, index-one
sequence compactness theorem or regularity-to-isolation theorem.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.NativeSelectedStageCompactness

open Floer Floer.SplitProduct TrineAmbient NativeBaseStage NativeBaseStageRetained
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every complete original fixed-ended isolated fibre is finite at every
stage of the same retained regular member of the original local packet.
The original packet and weight are retained; no independent selector or
finite-carrier premise is introduced. -/
theorem originalPacket_retainedRegular_allStage_isolated_finite
    {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (stage : Finset E) (input output : mixedStageChord G (P.data stage) stage) :
    Finite (IsolatedStrip input output) := by
  by_cases hs : stage = ∅
  · subst stage
    exact originalPacket_nativeBase_isolated_finite G φ P hPacket input output
  · exact retainedRegular_selectedStage_isolated_finite G φ P hw hRegular hs input output

end JainFirst.Pairwise.NativeSelectedStageCompactness
