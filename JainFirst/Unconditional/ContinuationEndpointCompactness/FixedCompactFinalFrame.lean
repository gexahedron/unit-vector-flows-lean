module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactOrdinary
public import JainFirst.Pairwise.HamiltonianImageStripCarriers

/-! Compact endpoint fibres transported by the actual final-time Hamiltonian
frame. The equivalence acts on full paths and the homeomorphism acts on
original native translation quotients; no endpoint path is substituted. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Compact

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Finiteness of the actual physical fixed-ended fibres transfers to the
entire final-frame chord carrier, not only to chords already presented
as images. Both representative maps are identified by the checked native
final-frame strip homeomorphism. -/
theorem fixedCompact_finalFrame_endpoint_finite {P : StripData Ω} {L₀ L₁ : Set X}
    (hC : Finite (HamiltonianChord P L₀ L₁))
    (hF : ∀ x y : HamiltonianChord P L₀ L₁, Finite (IsolatedStrip x y)) :
    Finite (HamiltonianChord (chordFinalFrameData P hΩ) (chordFinalLower P L₀) L₁) ∧
      ∀ x y : HamiltonianChord (chordFinalFrameData P hΩ) (chordFinalLower P L₀) L₁,
        Finite (IsolatedStrip x y) := by
  let _ : Finite (HamiltonianChord P L₀ L₁) := hC
  refine ⟨Finite.of_equiv _ (chordFinalFrameChordEquiv P hΩ), ?_⟩
  intro xf yf
  obtain ⟨x, rfl⟩ := (chordFinalFrameChordEquiv P hΩ).surjective xf
  obtain ⟨y, rfl⟩ := (chordFinalFrameChordEquiv P hΩ).surjective yf
  simp only [chordFinalFrameChordEquiv_apply]
  exact (chordFinalFrame_finite_isolated_iff hΩ).mp (hF x y)

/-- Combine the two proved endpoint fibre facts on the actual continuation
member and literal fixed boundary pair. In particular this does not
replace a compact endpoint datum by another datum with the same chords. -/
theorem fixedCompact_signed_rigid_end_compactification
    {Pneg Ppos : StripData Ω} (K : CompactContinuationFamily (E := E) Pneg Ppos)
    (c : HilbertParameters) (L₀ L₁ : Set X)
    (hn : Finite (HamiltonianChord Pneg L₀ L₁) ∧
      ∀ x y : HamiltonianChord Pneg L₀ L₁, Finite (IsolatedStrip x y))
    (hp : Finite (HamiltonianChord Ppos L₀ L₁) ∧
      ∀ x y : HamiltonianChord Ppos L₀ L₁, Finite (IsolatedStrip x y)) :
    SignedRigidEndCompactification (K.family.data c) (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun positive ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁) := by
  refine ⟨compact_selected_signed_collar K c L₀ L₁, ?_, ?_⟩
  · intro j
    cases j
    · exact hn.1
    · exact hp.1
  · intro j
    cases j
    · exact hn.2
    · exact hp.2

end Compact

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

/-- The final-frame image of any actual retained ordinary endpoint already has
its complete compact rigid fibre. The original paper stage and weight remain
the inputs of the finiteness proof even when the opposite sign is not ordinary. -/
theorem fixedCompact_ordinary_finalFrame_endpoint_finite
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hReg : RetainedRegular G φ P hw) (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (s : Finset E) :
    Finite (HamiltonianChord (chordFinalFrameData (P.data s)
      (sphereProductForm_isSymplectic (Dart E))) (chordFinalLower (P.data s) G.vertexConstraint)
      (edgeStage s)) ∧
    ∀ x y : HamiltonianChord (chordFinalFrameData (P.data s)
      (sphereProductForm_isSymplectic (Dart E))) (chordFinalLower (P.data s) G.vertexConstraint)
      (edgeStage s), Finite (IsolatedStrip x y) := by
  obtain ⟨hC,hF⟩ := fixedCompact_ordinary_endpoint_finite G φ P hw hReg hPacket s
  exact fixedCompact_finalFrame_endpoint_finite hC hF

end Ordinary

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_finalFrame_endpoint_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_finalFrame_endpoint_finite

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_signed_rigid_end_compactification

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_finalFrame_endpoint_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_finalFrame_endpoint_finite
