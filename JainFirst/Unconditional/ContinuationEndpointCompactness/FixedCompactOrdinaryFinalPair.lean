module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactFinalFrame
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas

/-! The exact final-time fixed pair of two retained ordinary-stage members.
The common moved lower support follows from the actual ordinary-stage
Hamiltonian in each of the base, height, and protected final cases. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (Pneg Ppos : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "A" => Pneg.data s
local notation "B" => Ppos.data s
local notation "Afinal" => chordFinalFrameData A hΩ
local notation "Bfinal" => chordFinalFrameData B hΩ
local notation "Lfinal" => chordFinalLower A G.vertexConstraint

private theorem fixedCompact_same_ordinary_stage_hamiltonian :
    (Pneg.data s).hamiltonian = (Ppos.data s).hamiltonian := by
  by_cases hs : s = ∅
  · subst s
    rw [Pneg.base, Ppos.base]
  · by_cases hf : s = Finset.univ ∧ FinalDisjoint G
    · obtain ⟨rfl, hf⟩ := hf
      ext q
      exact (Pneg.final_zero hf q.1 q.2).trans (Ppos.final_zero hf q.1 q.2).symm
    · exact (Pneg.height s ⟨hs,hf⟩).trans (Ppos.height s ⟨hs,hf⟩).symm

/-- Both actual final-time rigid fibres of the selected compact ordinary
comparison. The two native final-time gauges move the lower boundary to
the same physical set, which is proved using their exact Hamiltonians;
neither an additional lower brane equality nor compactification is assumed. -/
theorem fixedCompact_ordinary_final_signed_rigid_end_compactification
    (K : CompactContinuationFamily Afinal Bfinal) (c : HilbertParameters)
    (hwneg : StageWeight G φ Pneg δ) (hwpos : StageWeight G φ Ppos δ)
    (hRegneg : RetainedRegular G φ Pneg hwneg)
    (hRegpos : RetainedRegular G φ Ppos hwpos)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) :
    SignedRigidEndCompactification (K.family.data c) (fun _ ↦ Lfinal)
      (fun _ ↦ edgeStage s) (fun positive ↦ if positive then Bfinal else Afinal)
      (fun _ ↦ Lfinal) (fun _ ↦ edgeStage s) := by
  have hn := fixedCompact_ordinary_finalFrame_endpoint_finite G φ Pneg hwneg hRegneg hPacket s
  have hp := fixedCompact_ordinary_finalFrame_endpoint_finite G φ Ppos hwpos hRegpos hPacket s
  have hL : chordFinalLower B G.vertexConstraint = Lfinal := by
    change chordFlow B 0 1 '' G.vertexConstraint = chordFlow A 0 1 '' G.vertexConstraint
    rw [chordFlow_eq_of_hamiltonian
      (fixedCompact_same_ordinary_stage_hamiltonian G φ Pneg Ppos s).symm]
  rw [hL] at hp
  exact fixedCompact_signed_rigid_end_compactification K c Lfinal (edgeStage s) hn hp

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_final_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_ordinary_final_signed_rigid_end_compactification
