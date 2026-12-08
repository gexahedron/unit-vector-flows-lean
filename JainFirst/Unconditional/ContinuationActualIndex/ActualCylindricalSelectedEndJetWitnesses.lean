module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualZeroHContinuationEndJets
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment

/-! Exact stationary signed tails for the actual cylindrical K member via
the same original hEdge and unchanged two Chord labels. This is the
thin signed-end consumer, independent of compact ordinary final-frame data. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The literal two signed native end jets and stationary chord faces of
the original held cylindrical continuation member at its retained δ. -/
theorem actualCylindricalSelectedEndJetWitnesses (W : NativeCylindricalTestWindow hR)
    (a_cyl : Dart E → Vec3) {δ : ℝ}
    (hEdge : CylindricalEdgeEndsAdmissible G φ edge hRef upper hUpper hR W a_cyl δ) :
  ∀ (s : Finset E), edge ∉ s → ∀ (forward : Bool)
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward)
    (b : HilbertParameters)
    {input : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data b)
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
    ∃ rp rn : ℝ, 0 < rp ∧ 0 < rn ∧ δ < rp ∧ δ < rn ∧
      ContinuationEndJetsAt u false input.val rp ∧ ContinuationEndJetsAt u true output.val rn ∧
      (∀ t : ChordInterval, u.map (chordFinish,t) = input.val chordStart) ∧
      (∀ t : ChordInterval, u.map (chordStart,t) = output.val chordStart) := by
  intro s he forward K b input output u
  let hA := SmoothTwoForm.IsSymplectic.prod
    GraphTrace.cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic (RemainingDart edge))
  let A := actualSharedData edge hRef upper hUpper s a_cyl
    (R * GraphTrace.horizontalTraceRotation.im)
  have hZero := actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl
    (R * GraphTrace.horizontalTraceRotation.im)
  have hPosStationary (t : ChordInterval) : u.map (chordFinish,t) = input.val chordStart :=
    (u.atInput t).trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t)
  have hNegStationary (t : ChordInterval) : u.map (chordStart,t) = output.val chordStart :=
    (u.atOutput t).trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output t)
  let hprof_out : ContDiff ℝ ∞ W.outgoingProfile :=
    contDiff_cylindricalTestProfile W.H (W.C + 1)
  let hprof_in : ContDiff ℝ ∞ W.incomingProfile :=
    contDiff_cylindricalTestProfile W.H (-W.C - 2)
  let P₀ := originalHeightData hRef upper hUpper a_cyl (∅, false)
  let L₀_out := lowerBrane G φ edge P₀ hprof_out
  let L₀_in := lowerBrane G φ edge P₀ hprof_in
  let L₁ := upperBrane edge hR s
  have : L₀_out.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold L₀_out.model ∞ L₀_out.carrier := lowerBrane_isManifold G φ edge P₀ hprof_out
  have : L₀_in.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold L₀_in.model ∞ L₀_in.carrier := lowerBrane_isManifold G φ edge P₀ hprof_in
  have : L₁.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have : IsManifold L₁.model ∞ L₁.carrier := upperBrane_isManifold edge hR s
  have hUpLag := upperBrane_isLagrangian edge hR s
  have hPair_out := hEdge.2.1 s
  have hPair_in := hEdge.2.2 s he
  cases forward with
  | true =>
    -- forward = true: negative end (s ≤ 0) = outgoing, positive end (1 ≤ s) = incoming
    have hPosEq : movingLowerTrack G edge hRef upper hUpper W a_cyl true chordFinish = L₀_in.support := by
      simpa only [ite_true] using K.lower_positive_collar chordFinish (Or.inl rfl)
    have hNegEq : movingLowerTrack G edge hRef upper hUpper W a_cyl true chordStart = L₀_out.support := by
      simpa only [ite_true] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord A L₀_in.support L₁.support :=
      ⟨input.val, hPosEq ▸ input.property.1, input.property.2.1, input.property.2.2.1,
        input.property.2.2.2⟩
    let output' : HamiltonianChord A L₀_out.support L₁.support :=
      ⟨output.val, hNegEq ▸ output.property.1, output.property.2.1, output.property.2.2.1,
        output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := hPair_in.2.2.2 input' false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := hPair_out.2.2.2 output' true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag false (s₀ := 1)
        (K.family.exact_positive b)
        (fun r hr ↦ by simpa only [ite_true] using K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag true (s₀ := 0)
        (K.family.exact_negative b)
        (fun r hr ↦ by simpa only [ite_true] using K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets, hPosStationary, hNegStationary⟩
  | false =>
    -- forward = false: negative end (s ≤ 0) = incoming, positive end (1 ≤ s) = outgoing
    have hPosEq : movingLowerTrack G edge hRef upper hUpper W a_cyl false chordFinish = L₀_out.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_positive_collar chordFinish (Or.inl rfl)
    have hNegEq : movingLowerTrack G edge hRef upper hUpper W a_cyl false chordStart = L₀_in.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord A L₀_out.support L₁.support :=
      ⟨input.val, hPosEq ▸ input.property.1, input.property.2.1, input.property.2.2.1,
        input.property.2.2.2⟩
    let output' : HamiltonianChord A L₀_in.support L₁.support :=
      ⟨output.val, hNegEq ▸ output.property.1, output.property.2.1, output.property.2.2.1,
        output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := hPair_out.2.2.2 input' false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := hPair_in.2.2.2 output' true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag false (s₀ := 1)
        (K.family.exact_positive b)
        (fun r hr ↦ by simpa only [Bool.false_eq_true, ite_false] using
          K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      actualZeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag true (s₀ := 0)
        (K.family.exact_negative b)
        (fun r hr ↦ by simpa only [Bool.false_eq_true, ite_false] using
          K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets, hPosStationary, hNegStationary⟩

/-- info: 'JainFirst.Unconditional.ContinuationEndJets.actualCylindricalSelectedEndJetWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualCylindricalSelectedEndJetWitnesses

end JainFirst.Unconditional.ContinuationEndJets
