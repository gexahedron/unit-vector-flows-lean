module

public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.GraphOrdinaryDiscPotential

/-! The exact original finite ordinary face carrier needed to choose one
actual radius before any face/node/scale, without importing the entire
residual-estimate implementation. -/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient OrdinaryStage NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}

/-- Exact ordinary carrier: no cardinality assumption and no disc
replacement. The dependent row index is literally the published type. -/
abbrev RetainedOrdinaryDiscCarrier (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E) :=
  Σ (x : mixedStageChord G (P.data s) s) (side : Bool), OrdinaryFaceFibre G φ P s x side

theorem finite_retainedOrdinaryDiscCarrier
    (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E) :
    Finite (RetainedOrdinaryDiscCarrier P s) := by
  have := chordFiniteness G φ axes F aL P s
  have hf (x : mixedStageChord G (P.data s) s) (side : Bool) :
      Finite (OrdinaryFaceFibre G φ P s x side) := by
    cases side
    · have h := OrdinaryNativePotentials.lowerFibre_finite G φ axes F aL P s
        ⟨x.val chordStart, x.property.1⟩
      rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P s 0 (Or.inl rfl)] at h
      exact h
    · have h := OrdinaryNativePotentials.upperFibre_finite G φ axes F aL P s
        ⟨x.val chordFinish, x.property.2.1⟩
      rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P s 1 (Or.inr rfl)] at h
      exact h
  unfold RetainedOrdinaryDiscCarrier
  infer_instance

/-- info: 'JainFirst.Unconditional.DiscNonlinear.finite_retainedOrdinaryDiscCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_retainedOrdinaryDiscCarrier

end JainFirst.Unconditional.DiscNonlinear
