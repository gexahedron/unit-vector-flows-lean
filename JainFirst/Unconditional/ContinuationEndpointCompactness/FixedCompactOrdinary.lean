module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.SignedFibre
public import JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness

/-! Compactness at the literal autonomous ends of a fixed compact continuation
between two retained ordinary-stage members. In particular the empty-stage
fibres use the same original local packet, rather than a new compactness
or isolation hypothesis. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Pairwise
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeSelectedStageCompactness JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}


/-- On a retained ordinary stage, the complete fixed-ended native fibres
and their full chord carrier are finite, with the original weight and stage.
This handles one ordinary end even when the opposite endpoint uses another
paper construction. -/
theorem fixedCompact_ordinary_endpoint_finite (P : OrdinaryStageFamily G φ axes F aL)
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (s : Finset E) :
    Finite (mixedStageChord G (P.data s) s) ∧
      ∀ x y : mixedStageChord G (P.data s) s, Finite (IsolatedStrip x y) :=
  ⟨chordFiniteness G φ axes F aL P s,
    originalPacket_retainedRegular_allStage_isolated_finite G φ P hw hRegular hPacket s⟩

/-- On the exact two collars of the same selected compact continuation member,
the original rigid quotients at the prescribed ordinary stage compactify,
with all full paths and the retained stage weight unchanged. -/
theorem fixedCompact_ordinary_signed_rigid_end_compactification
    (Pneg Ppos : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (Pneg.data s) (Ppos.data s)) (c : HilbertParameters)
    (hwneg : StageWeight G φ Pneg δ) (hwpos : StageWeight G φ Ppos δ)
    (hRegneg : RetainedRegular G φ Pneg hwneg)
    (hRegpos : RetainedRegular G φ Ppos hwpos)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) :
    SignedRigidEndCompactification (K.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) (fun positive ↦ if positive then Ppos.data s else Pneg.data s)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) := by
  obtain ⟨hCneg, hFneg⟩ := fixedCompact_ordinary_endpoint_finite G φ Pneg hwneg hRegneg hPacket s
  obtain ⟨hCpos, hFpos⟩ := fixedCompact_ordinary_endpoint_finite G φ Ppos hwpos hRegpos hPacket s
  refine ⟨compact_selected_signed_collar K c G.vertexConstraint (edgeStage s), ?_, ?_⟩
  · intro j
    cases j
    · exact hCneg
    · exact hCpos
  · intro j
    cases j
    · exact hFneg
    · exact hFpos

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_endpoint_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_endpoint_finite

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_signed_rigid_end_compactification
