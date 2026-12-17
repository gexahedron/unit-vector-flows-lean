module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteTranslatedSelectedHEndPackage


public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents
public import JainFirst.Unconditional.ContinuationActualIndex.ActualZeroHContinuationEndJets
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-! Nonnegative-neck extension of the existing FiniteTranslatedSelectedHEndPackage proof.
The same finite-neck clock, original weight, full transverse width and frozen
physical data are retained. The tail argument only needs 0 ≤ T, so it includes
the original zero-neck member without replacing it by a positive neck.

 The selected original two-direction relative homotopy at a nonnegative finite
neck has the same original autonomous datum on its two exterior rays.
The starting profile of the oriented round trip supplies both of its end
brane records; the complete two chords, gaps and rates remain independent.
This is end data on the literal finite strip, not an operator attachment. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open _root_.JainFirst.Pairwise
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 GraphTrace
  CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker NativeCylindricalMemberCapAssembly
  NativeRelativeContinuationMoving
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationWeight Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 5000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance finiteTranslatedEndTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance finiteTranslatedEndTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b

/-- Both ends start in the same selected original graph: outgoing in the
forward round trip, incoming in the reverse one. The exact finite operator
datum, both selected families/parameters, and both independent relative
directions remain in the type of the native strip. -/
theorem finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s a A forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s a A (!forward))
    (bfirst bsecond : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord A (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef Up hUp WB a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    let P := originalHeightData hRef Up hUp a (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let lo := lowerBrane G φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)
    let hi := upperBrane edge hR s
    let D := translatedData Kfirst.family Ksecond.family bfirst bsecond T c
    D.ExactOnStripData A (Iic (-T)) ∧ D.ExactOnStripData A (Ici (T + 1)) ∧
    (∀ d : Bool,
      let η := if d then chordFinish else chordStart
      let κ := compactClock forward T η
      (cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge P σ₀)).continuationGaugeImage
          (planarGaugeDiffeomorph (D := RemainingDart edge) WB ((1 - (chordStart : ℝ)) * κ)) = lo ∧
      (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)).continuationGaugeImage
          (planarGaugeDiffeomorph (D := RemainingDart edge) WB ((1 - (chordFinish : ℝ)) * κ)) = hi) ∧
    (∃ gIn gOut : HamiltonianChord A lo.support hi.support,
      gIn.val = input.val ∧ gOut.val = output.val ∧
      (∀ t : ChordInterval, u.map (chordFinish, t) = gIn.val t) ∧
      (∀ t : ChordInterval, u.map (chordStart, t) = gOut.val t) ∧
      (∀ t : ChordInterval, gIn.val t = gIn.val chordStart) ∧
      (∀ t : ChordInterval, gOut.val t = gOut.val chordStart) ∧
      ∃ gapIn gapOut : ℝ, AdmissibleWeight δ gapIn ∧ AdmissibleWeight δ gapOut ∧
        EndSpectralRealization A lo hi (fun _ x ↦ x) gIn gapIn ∧
        EndSpectralRealization A lo hi (fun _ x ↦ x) gOut gapOut) ∧
    ContinuationStripFullEndJets u δ := by
  intro P σ₀ lo hi D
  obtain ⟨_, _, _, _, _, hOutgoing, hIncoming, _, _, _, _⟩ := hWeight
  have hStart : NativeCylindricalSelectedComparison.movingProfile WB forward chordStart =
      if forward then (WB).outgoingProfile else (WB).incomingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile, movingBoundaryClock_chordStart]
    cases forward <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
      (hProfile : NativeCylindricalSelectedComparison.movingProfile WB forward chordStart = f)
      (hNative : EdgeMemberSpectralRateWeight hQ W s hf δ) :
      EdgeMemberSpectralRateWeight hQ W s (contDiff_movingProfile_at_boundary WB forward chordStart) δ := by
    subst f
    exact hNative
  have hNative : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_movingProfile_at_boundary WB forward chordStart) δ := by
    by_cases hf : forward = true
    · exact hAt σ₀ (by simpa only [hf, ite_true] using hStart) (hOutgoing s)
    · let σ₁ : ContDiff ℝ ∞ (WB).incomingProfile :=
        contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
      exact hAt σ₁ (by simpa only [hf, Bool.false_eq_true, ite_false] using hStart) (hIncoming s he)
  have hLoSupp : lo.support = NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart :=
    lowerBrane_support G φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)
  let gIn : HamiltonianChord A lo.support hi.support :=
    ⟨input.val, (hLoSupp.symm ▸ input.property.1), input.property.2.1, input.property.2.2.1,
      input.property.2.2.2⟩
  let gOut : HamiltonianChord A lo.support hi.support :=
    ⟨output.val, (hLoSupp.symm ▸ output.property.1), output.property.2.1, output.property.2.2.1,
      output.property.2.2.2⟩
  obtain ⟨gapIn, hAdIn, hSpecIn⟩ := (hNative p b gIn).1
  obtain ⟨gapOut, hAdOut, hSpecOut⟩ := (hNative p b gOut).1
  obtain ⟨pIn, qIn, hpIn, hqIn, wIn, hδIn⟩ := (hNative p b gIn).2 false
  obtain ⟨pOut, qOut, hpOut, hqOut, wOut, hδOut⟩ := (hNative p b gOut).2 true
  have hExact := translatedData_exact_tails Kfirst.family Ksecond.family bfirst bsecond hT c
  have hNeg : D.ExactOnStripData A (Iic (-T)) :=
    ⟨fun r hr t x ↦ hExact.hamiltonian r (Or.inl hr) t x,
      fun r hr t x ↦ hExact.complexStructure r (Or.inl hr) t x⟩
  have hPos : D.ExactOnStripData A (Ici (T + 1)) :=
    ⟨fun r hr t x ↦ hExact.hamiltonian r (Or.inr hr) t x,
      fun r hr t x ↦ hExact.complexStructure r (Or.inr hr) t x⟩
  have hLower (r : ℝ) (hr : compactClock forward T (stripParameter r) =
      NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart) :
      lowerTrack G edge hRef Up hUp WB a forward T (stripParameter r) = lo.support := by
    rw [hLoSupp]
    unfold lowerTrack NativeRelativeContinuationMoving.profile NativeCylindricalSelectedComparison.movingLowerTrack NativeCylindricalSelectedComparison.movingProfile
    rw [hr]
  have hLoNeg (r : ℝ) (hr : r ∈ cobordismFixedBoundary_endRay true (-T)) :
      lowerTrack G edge hRef Up hUp WB a forward T (stripParameter r) = lo.support := by
    apply hLower
    rw [compactClock_stripParameter, clock_negative_tail hT (show r ≤ -T from hr),
      sub_zero, movingBoundaryClock_chordStart]
  have hLoPos (r : ℝ) (hr : r ∈ cobordismFixedBoundary_endRay false (T + 1)) :
      lowerTrack G edge hRef Up hUp WB a forward T (stripParameter r) = lo.support := by
    apply hLower
    rw [compactClock_stripParameter, clock_positive_tail hT (show T + 1 ≤ r from hr),
      sub_zero, movingBoundaryClock_chordStart]
  have hEndClock (d : Bool) :
      compactClock forward T (if d then chordFinish else chordStart) =
        NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := by
    rw [movingBoundaryClock_chordStart]
    cases d
    · exact compactClock_chordStart forward T
    · exact compactClock_chordFinish forward T
  let hω := SmoothTwoForm.IsSymplectic.prod
    cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic (RemainingDart edge))
  let _ : lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : IsManifold lo.model ∞ lo.carrier :=
    lowerBrane_isManifold G φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)
  let _ : hi.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold hi.model ∞ hi.carrier := upperBrane_isManifold edge hR s
  have hLoLag := lowerBrane_isLagrangian G φ edge P (contDiff_movingProfile_at_boundary WB forward chordStart)
  have hHiLag := upperBrane_isLagrangian edge hR s
  have hZero := retainedData_hamiltonian_zero hQ W s p b
  have hJetsIn : ContinuationEndJetsAt u false input.val wIn.rate :=
    actualZeroHContinuation_endJets_of_witness hω hZero rfl rfl
      hLoLag hHiLag false (s₀ := T + 1) hPos hLoPos
      (fun _ _ ↦ rfl) u gIn rfl hpIn hqIn wIn
  have hJetsOut : ContinuationEndJetsAt u true output.val wOut.rate :=
    actualZeroHContinuation_endJets_of_witness hω hZero rfl rfl
      hLoLag hHiLag true (s₀ := -T) hNeg hLoNeg
      (fun _ _ ↦ rfl) u gOut rfl hpOut hqOut wOut
  refine ⟨hNeg, hPos, ?_, ?_, ?_⟩
  · intro d η κ
    have hκ : κ = NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := hEndClock d
    rw [hκ]
    exact ⟨gaugeImage_outgoingLower_eq_movingLower G φ edge P WB forward σ₀ chordStart,
      gaugeImage_upper_eq_upper edge WB forward s chordStart⟩
  · exact ⟨gIn, gOut, rfl, rfl, u.atInput, u.atOutput,
      JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero gIn,
      JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero gOut,
      gapIn, gapOut, hAdIn, hAdOut, hSpecIn, hSpecOut⟩
  · exact ⟨wIn.rate, wOut.rate, wIn.rate_pos, wOut.rate_pos, hδIn, hδOut, hJetsIn, hJetsOut,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        wIn.rate_pos wOut.rate_pos hJetsIn hJetsOut⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
