module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
public import JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
public import JainFirst.Unconditional.ContinuationActualIndex.ActualZeroHContinuationEndJets

/-! Read full continuation end jets directly from the actual original buffered
member's retained rate witnesses and exact collars. The original selected
member, paths and weight are inputs; no new endpoint or weight is chosen. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b

local instance continuationSelectedEndJetsTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance continuationSelectedEndJetsTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The selected comparison requires no additional end-jet hypothesis:
apply the zero-H collar engine using the rate of precisely the selected
member from `EdgeMemberSpectralRateWeight`. -/
theorem actualBufferedRetainedContinuationEndJetWitnesses {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (c : HilbertParameters)
    {input : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c) (movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ rp rn : ℝ, 0 < rp ∧ 0 < rn ∧ δ < rp ∧ δ < rn ∧
      ContinuationEndJetsAt u false input.val rp ∧ ContinuationEndJetsAt u true output.val rn ∧
      (∀ t : ChordInterval, u.map (chordFinish,t) = input.val chordStart) ∧
      (∀ t : ChordInterval, u.map (chordStart,t) = output.val chordStart) := by
  let hA := SmoothTwoForm.IsSymplectic.prod
    cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic (RemainingDart edge))
  let A := Datum
  have hZero := retainedData_hamiltonian_zero hQ W s p b
  have hPosStationary (t : ChordInterval) : u.map (chordFinish,t) = input.val chordStart :=
    (u.atInput t).trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
  have hNegStationary (t : ChordInterval) : u.map (chordStart,t) = output.val chordStart :=
    (u.atOutput t).trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
  let hprof_out : ContDiff ℝ ∞ (WB).outgoingProfile := contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)
  let hprof_in : ContDiff ℝ ∞ (WB).incomingProfile := contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)
  let P₀ := originalHeightData hRef Up hUp a (∅, false)
  let L₀_out := lowerBrane G φ edge P₀ hprof_out
  let L₀_in := lowerBrane G φ edge P₀ hprof_in
  let L₁ := upperBrane edge hR s
  let _ : L₀_out.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : IsManifold L₀_out.model ∞ L₀_out.carrier := lowerBrane_isManifold G φ edge P₀ hprof_out
  let _ : L₀_in.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : IsManifold L₀_in.model ∞ L₀_in.carrier := lowerBrane_isManifold G φ edge P₀ hprof_in
  let _ : L₁.model.Boundaryless := inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₁.model ∞ L₁.carrier := upperBrane_isManifold edge hR s
  have hUpLag := upperBrane_isLagrangian edge hR s
  cases forward with
  | true =>
    -- forward = true: negative end (s ≤ 0) = outgoing, positive end (1 ≤ s) = incoming
    have hPosEq : movingLowerTrack G edge hRef Up hUp WB a true chordFinish = L₀_in.support := by
      simpa only [ite_true] using K.lower_positive_collar chordFinish (Or.inl rfl)
    have hNegEq : movingLowerTrack G edge hRef Up hUp WB a true chordStart = L₀_out.support := by
      simpa only [ite_true] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord A L₀_in.support L₁.support :=
      ⟨input.val, hPosEq ▸ input.property.1, input.property.2.1, input.property.2.2.1,
        input.property.2.2.2⟩
    let output' : HamiltonianChord A L₀_out.support L₁.support :=
      ⟨output.val, hNegEq ▸ output.property.1, output.property.2.1, output.property.2.2.1,
        output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := (incoming p b input').2 false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := (outgoing p b output').2 true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag false (s₀ := 1)
        (K.family.exact_positive c)
        (fun r hr ↦ by simpa only [ite_true] using K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag true (s₀ := 0)
        (K.family.exact_negative c)
        (fun r hr ↦ by simpa only [ite_true] using K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets, hPosStationary, hNegStationary⟩
  | false =>
    -- forward = false: negative end (s ≤ 0) = incoming, positive end (1 ≤ s) = outgoing
    have hPosEq : movingLowerTrack G edge hRef Up hUp WB a false chordFinish = L₀_out.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_positive_collar chordFinish (Or.inl rfl)
    have hNegEq : movingLowerTrack G edge hRef Up hUp WB a false chordStart = L₀_in.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord A L₀_out.support L₁.support :=
      ⟨input.val, hPosEq ▸ input.property.1, input.property.2.1, input.property.2.2.1,
        input.property.2.2.2⟩
    let output' : HamiltonianChord A L₀_in.support L₁.support :=
      ⟨output.val, hNegEq ▸ output.property.1, output.property.2.1, output.property.2.2.1,
        output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := (outgoing p b input').2 false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := (incoming p b output').2 true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag false (s₀ := 1)
        (K.family.exact_positive c)
        (fun r hr ↦ by simpa only [Bool.false_eq_true, ite_false] using
          K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag true (s₀ := 0)
        (K.family.exact_negative c)
        (fun r hr ↦ by simpa only [Bool.false_eq_true, ite_false] using
          K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets, hPosStationary, hNegStationary⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualBufferedRetainedContinuationEndJetWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualBufferedRetainedContinuationEndJetWitnesses

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
