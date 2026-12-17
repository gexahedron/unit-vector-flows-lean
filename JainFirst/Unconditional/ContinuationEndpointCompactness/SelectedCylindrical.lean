module

public import JainFirst.Unconditional.ContinuationEndpointCompactness.SignedFibre
public import JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned
public import JainFirst.Unconditional.CylindricalEndBlocks.SelfParity

/-! Compactify the actual rigid autonomous ends of a selected moving cylindrical
comparison. The two signs are matched to the original incoming and outgoing
complete-chord carriers, with the original cap, regularity and weight. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalIsolated JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndBlocks JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) {p : HilbertParameters} {δ : ℝ}
  (S : RetainedSelectionWindows hQ W p δ) (s : Finset E) (b : HilbertParameters)

local notation "hRefM" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRefM Up hUp a (∅, false)
local notation "Lower" => compactSupport edge (originalMovedLower G hRefM Up hUp a)
local notation "Rest" => remainingStage edge s
local notation "Aret" => retainedData hQ W p s b
local notation "Upper" => cobordismFixedBoundaryUpper hR Rest
local notation "Uret" => (upperBrane edge hR s).support
local notation "RD" => RemainingDart edge
local notation "hOutProfile" => contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
local notation "hInProfile" => contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
local notation "OutCompact" => cobordismFixedBoundaryLower (WB).outgoingProfile Lower
local notation "InCompact" => cobordismFixedBoundaryLower (WB).incomingProfile Lower

local instance continuationEndFibreExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance continuationEndFibreTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance continuationEndFibreTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The outgoing autonomous rigid fibre is on the original weighted
index-one carrier, including the empty equal-chord case. -/
theorem selected_cylindrical_outgoing_rigid_fibre
    (hReg : SelectedStageParameterRegular hQ W S s b)
    (i o : HamiltonianChord Aret OutCompact Upper) :
    {q : StripModuli i o | IsOpen ({q} : Set (StripModuli i o))} =
      indexOneQuotient RD (lowerEmbedding G φ edge P₀ hOutProfile) (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ hOutProfile) (upperEmbedding_range edge hR s)
        (S.outSelect s b) i o :=
  isolated_set_eq_indexOneQuotient RD (lowerEmbedding G φ edge P₀ hOutProfile)
    (upperEmbedding edge hR s) (lowerEmbedding_range G φ edge P₀ hOutProfile)
    (upperEmbedding_range edge hR s) (S.outSelect s b)
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P₀ hOutProfile)
    (upperEmbedding_isLagrangian edge hR s) (S.outLimit_le s) hReg.1 i o

/-- The incoming autonomous rigid fibre on the same retained member and
weight. This does not substitute either of its two compact diagonal blocks. -/
theorem selected_cylindrical_incoming_rigid_fibre
    (he : edge ∉ s) (hReg : SelectedStageParameterRegular hQ W S s b)
    (i o : HamiltonianChord Aret InCompact Upper) :
    {q : StripModuli i o | IsOpen ({q} : Set (StripModuli i o))} =
      indexOneQuotient RD (lowerEmbedding G φ edge P₀ hInProfile) (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ hInProfile) (upperEmbedding_range edge hR s)
        (S.inSelect s he b) i o :=
  isolated_set_eq_indexOneQuotient RD (lowerEmbedding G φ edge P₀ hInProfile)
    (upperEmbedding edge hR s) (lowerEmbedding_range G φ edge P₀ hInProfile)
    (upperEmbedding_range edge hR s) (S.inSelect s he b)
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P₀ hInProfile)
    (upperEmbedding_isLagrangian edge hR s) (S.inLimit_le s he) (hReg.2 he) i o

/-- All full outgoing chord pairs, with the native self-loop excluded by
the original even self-index theorem, not by dropping the pair. -/
theorem selected_cylindrical_outgoing_rigid_finite
    (hReg : SelectedStageParameterRegular hQ W S s b)
    (i o : HamiltonianChord Aret OutCompact Upper) : Finite (IsolatedStrip i o) := by
  by_cases h : i = o
  · subst o
    let _ : IsEmpty (IsolatedStrip i i) := ⟨fun q ↦ by
      have hq : q.val ∈ {r : StripModuli i i | IsOpen ({r} : Set (StripModuli i i))} := q.2
      rw [selected_cylindrical_outgoing_rigid_fibre hQ W S s b hReg i i,
        retainedData_outgoing_indexOneQuotient_self_eq_empty hQ W p s b (S.outSelect s b) i]
        at hq
      exact hq⟩
    infer_instance
  · exact retainedData_outgoing_isolatedStrip_finite hQ W s p b (S.outSelect s b)
      hReg.1 (S.outLimit_le s) h

/-- All full incoming chord pairs, including the two possible crossing
directions and the equal-chord case. -/
theorem selected_cylindrical_incoming_rigid_finite
    (he : edge ∉ s) (hReg : SelectedStageParameterRegular hQ W S s b)
    (i o : HamiltonianChord Aret InCompact Upper) : Finite (IsolatedStrip i o) := by
  by_cases h : i = o
  · subst o
    let _ : IsEmpty (IsolatedStrip i i) := ⟨fun q ↦ by
      have hq : q.val ∈ {r : StripModuli i i | IsOpen ({r} : Set (StripModuli i i))} := q.2
      rw [selected_cylindrical_incoming_rigid_fibre hQ W S s b he hReg i i,
        retainedData_incoming_indexOneQuotient_self_eq_empty hQ W p s he b (S.inSelect s he b) i]
        at hq
      exact hq⟩
    infer_instance
  · exact retainedData_incoming_isolatedStrip_finite hQ W s p b he (S.inSelect s he b)
      (hReg.2 he) (S.inLimit_le s he) h

variable (forward : Bool)

local notation "Lret" => movingLowerTrack G edge hRefM Up hUp WB a forward
local notation "CylFamily" => Family G φ edge hRefM Up hUp hR WB s a Aret forward

/-- Native rigid endpoint compactification for the original selected moving
family, for either comparison direction, on its two exact autonomous collars.
No new end member, weight, brane, chord, or auxiliary compactness hypothesis
is introduced; the positive side is still the input end. -/
theorem selected_moving_cylindrical_rigid_end_compactification
    (he : edge ∉ s) (hReg : SelectedStageParameterRegular hQ W S s b)
    (K : CylFamily) (c : HilbertParameters) :
    SignedRigidEndCompactification (K.family.data c) Lret (fun _ ↦ Uret)
      (fun _ ↦ Aret) (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) := by
  refine ⟨retained_cylindrical_signed_collar G φ edge hQ W s p b forward K c,
    retained_cylindrical_tail_finite_chords hQ W s p b K he, ?_⟩
  intro positive
  have hL := retained_cylindrical_tail_lower_eq G edge hRefM Up hUp WB a forward positive
  by_cases hp : positive = forward
  · have hIn : Lret (if positive then chordFinish else chordStart) = InCompact := by
      simpa only [ite_eq_left hp] using hL
    rw [hIn, K.upper_support]
    exact selected_cylindrical_incoming_rigid_finite hQ W S s b he hReg
  · have hOut : Lret (if positive then chordFinish else chordStart) = OutCompact := by
      simpa only [ite_eq_right hp] using hL
    rw [hOut, K.upper_support]
    exact selected_cylindrical_outgoing_rigid_finite hQ W S s b hReg

end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.selected_cylindrical_outgoing_rigid_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.selected_cylindrical_outgoing_rigid_fibre

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.selected_cylindrical_incoming_rigid_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.selected_cylindrical_incoming_rigid_fibre

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.selected_moving_cylindrical_rigid_end_compactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.selected_moving_cylindrical_rigid_end_compactification
