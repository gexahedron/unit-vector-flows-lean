module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactFinalFrame
public import JainFirst.Unconditional.ContinuationEndpointCompactness.SelectedCylindrical
public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers

/-! Compactifications of the literal selected full-dart autonomous ends
`Q.data p (endIndex edge s k)`. The source of finiteness is the retained
cylindrical member at the same parameter and weight, via its proved native
end-block homeomorphism. The transported compact fibre has its original
Hamiltonian and both full boundary paths. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) {δ : ℝ} (s : Finset E)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "EndSup" k:max => nativeTraceEndUpperSupport hR small edge (endIndex edge s k)
local notation "EndC" p:max k:max => HamiltonianChord (Q.data p (endIndex edge s k))
  G.vertexConstraint (EndSup k)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Finiteness of all rigid fibres of each actual selected compact end,
including the two incoming diagonal ends and all equal-chord pairs.
The only family input is the same retained selected cylindrical regularity
at which the checked native block correspondence was proved. -/
theorem fixedCompact_selected_endpoint_finite {p : HilbertParameters}
    (S : RetainedSelectionWindows hQ W p δ) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ W S s b)
    (k : Fin 3) (hk : k ≠ 0 → edge ∉ s) :
    Finite (EndC p k) ∧ ∀ x y : EndC p k, Finite (IsolatedStrip x y) := by
  refine ⟨member_endChords_finite hQ p (endIndex edge s k), ?_⟩
  fin_cases k
  · intro x y
    exact (outgoingFull_isolated_finite_iff hQ W p s b).mpr
      (selected_cylindrical_outgoing_rigid_finite hQ W S s b hReg _ _)
  · intro x y
    have he := hk (by decide)
    exact (incomingFull_isolated_finite_iff hQ W p s he b (0 : Fin 2)).mpr
      (selected_cylindrical_incoming_rigid_finite hQ W S s b he hReg _ _)
  · intro x y
    have he := hk (by decide)
    exact (incomingFull_isolated_finite_iff hQ W p s he b (1 : Fin 2)).mpr
      (selected_cylindrical_incoming_rigid_finite hQ W S s b he hReg _ _)

/-- Both actual endpoints of the same selected compact continuation member.
The ordered pair may use two different retained compact parameters, but
each fibre is identified with the cylindrical block on its own selected
parameter at the original common weight. -/
theorem fixedCompact_selected_signed_rigid_end_compactification
    {pneg ppos : HilbertParameters}
    (Sneg : RetainedSelectionWindows hQ W pneg δ) (Spos : RetainedSelectionWindows hQ W ppos δ)
    (bneg bpos : HilbertParameters)
    (hRegneg : SelectedStageParameterRegular hQ W Sneg s bneg)
    (hRegpos : SelectedStageParameterRegular hQ W Spos s bpos)
    (k : Fin 3) (hk : k ≠ 0 → edge ∉ s)
    (K : CompactContinuationFamily (Q.data pneg (endIndex edge s k))
      (Q.data ppos (endIndex edge s k))) (c : HilbertParameters) :
    SignedRigidEndCompactification (K.family.data c) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ EndSup k)
      (fun positive ↦ if positive then Q.data ppos (endIndex edge s k)
        else Q.data pneg (endIndex edge s k))
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ EndSup k) :=
  fixedCompact_signed_rigid_end_compactification K c G.vertexConstraint (EndSup k)
    (fixedCompact_selected_endpoint_finite hQ W s Sneg bneg hRegneg k hk)
    (fixedCompact_selected_endpoint_finite hQ W s Spos bpos hRegpos k hk)

/-- Exact final-time frame readout of the selected compact endpoint; it
exhausts the entire moved-pair chord carrier via the physical path equivalence. -/
theorem fixedCompact_selected_finalFrame_endpoint_finite {p : HilbertParameters}
    (S : RetainedSelectionWindows hQ W p δ) (b : HilbertParameters)
    (hReg : SelectedStageParameterRegular hQ W S s b)
    (k : Fin 3) (hk : k ≠ 0 → edge ∉ s) :
    Finite (HamiltonianChord (chordFinalFrameData (Q.data p (endIndex edge s k)) hΩ)
      (chordFinalLower (Q.data p (endIndex edge s k)) G.vertexConstraint) (EndSup k)) ∧
    ∀ x y : HamiltonianChord (chordFinalFrameData (Q.data p (endIndex edge s k)) hΩ)
      (chordFinalLower (Q.data p (endIndex edge s k)) G.vertexConstraint) (EndSup k),
      Finite (IsolatedStrip x y) := by
  obtain ⟨hC,hF⟩ := fixedCompact_selected_endpoint_finite hQ W s S b hReg k hk
  exact fixedCompact_finalFrame_endpoint_finite hC hF


/-- Both final-time frames of the fixed selected compact comparison have the
same actual moved lower support, by the original retained time-one flow.
No additional equality of boundary labels is assumed. -/
theorem fixedCompact_selected_final_signed_rigid_end_compactification
    {pneg ppos : HilbertParameters}
    (Sneg : RetainedSelectionWindows hQ W pneg δ) (Spos : RetainedSelectionWindows hQ W ppos δ)
    (bneg bpos : HilbertParameters)
    (hRegneg : SelectedStageParameterRegular hQ W Sneg s bneg)
    (hRegpos : SelectedStageParameterRegular hQ W Spos s bpos)
    (k : Fin 3) (hk : k ≠ 0 → edge ∉ s)
    (K : CompactContinuationFamily (memberFinalData (Q := Q) pneg (endIndex edge s k))
      (memberFinalData (Q := Q) ppos (endIndex edge s k))) (c : HilbertParameters) :
    SignedRigidEndCompactification (K.family.data c)
      (fun _ ↦ originalMovedLower G (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a)
      (fun _ ↦ EndSup k)
      (fun positive ↦ if positive then memberFinalData (Q := Q) ppos (endIndex edge s k)
        else memberFinalData (Q := Q) pneg (endIndex edge s k))
      (fun _ ↦ originalMovedLower G (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a)
      (fun _ ↦ EndSup k) := by
  have hn := fixedCompact_selected_finalFrame_endpoint_finite hQ W s Sneg bneg hRegneg k hk
  have hp := fixedCompact_selected_finalFrame_endpoint_finite hQ W s Spos bpos hRegpos k hk
  rw [member_chordFinalLower_eq hQ pneg (endIndex edge s k)] at hn
  rw [member_chordFinalLower_eq hQ ppos (endIndex edge s k)] at hp
  exact fixedCompact_signed_rigid_end_compactification K c _ (EndSup k) hn hp

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_endpoint_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_endpoint_finite

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_signed_rigid_end_compactification

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_finalFrame_endpoint_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_finalFrame_endpoint_finite

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_final_signed_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.fixedCompact_selected_final_signed_rigid_end_compactification
