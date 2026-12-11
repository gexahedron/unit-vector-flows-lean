module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets

/-!
# Original end jets for the moving relative round trip

The two ends of the relative round trip return to the same original lower
brane.  Its native datum is exactly `translatedData`, including its selected
two Hamiltonian parameters and its relative perturbations.  We read the
original endpoint rate witnesses on its exact tails; neither an endpoint,
the common weight, nor its spectral margin is replaced.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters

local instance movingRelativeEndJetsTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingRelativeEndJetsTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section ActualRates

variable
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}

/-- Full end jets for the literal moving relative datum, at every finite
geometric neck and every relative parameter, using the original endpoint
rates.  Both ends use the starting brane of the selected round trip. -/
theorem movingRelativeContinuation_fullEndJets_of_actualRates {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (outgoing : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR) (a := a)
      hRef Up hUp s Datum (contDiff_cylindricalTestProfile W.H (W.C + 1)) δ)
    (incoming : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR) (a := a)
      hRef Up hUp s Datum (contDiff_cylindricalTestProfile W.H (-W.C - 2)) δ)
    {forward : Bool}
    (Kplus : Family G φ edge hRef Up hUp hR W s a Datum forward)
    (Kminus : Family G φ edge hRef Up hUp hR W s a Datum (!forward))
    (bplus bminus : Λ) (T : ℝ) (c : Λ × Λ)
    {input output : HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus T c)
      (lowerTrack G edge hRef Up hUp W a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  let hA := SmoothTwoForm.IsSymplectic.prod
    cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic (RemainingDart edge))
  let A := Datum
  let hprof_out : ContDiff ℝ ∞ W.outgoingProfile := contDiff_cylindricalTestProfile W.H (W.C + 1)
  let hprof_in : ContDiff ℝ ∞ W.incomingProfile := contDiff_cylindricalTestProfile W.H (-W.C - 2)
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
  have hExact := moving_exact_common_tails Kplus.family Kminus.family bplus bminus
    (R := |T| + 2) (T := T) (by linarith) c
  have hExactPos : (translatedData Kplus.family Kminus.family bplus bminus T c).ExactOnStripData A
      (cobordismFixedBoundary_endRay false (|T| + 2)) :=
    ⟨fun r hr t x ↦ hExact.hamiltonian r (Or.inr hr) t x,
      fun r hr t x ↦ hExact.complexStructure r (Or.inr hr) t x⟩
  have hExactNeg : (translatedData Kplus.family Kminus.family bplus bminus T c).ExactOnStripData A
      (cobordismFixedBoundary_endRay true (-(|T| + 2))) :=
    ⟨fun r hr t x ↦ hExact.hamiltonian r (Or.inl hr) t x,
      fun r hr t x ↦ hExact.complexStructure r (Or.inl hr) t x⟩
  have hLowTail : ∀ r ∈ sourceTails (|T| + 2),
      lowerTrack G edge hRef Up hUp W a forward T (stripParameter r) =
        NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a forward chordStart := by
    intro r hr
    have hT : T ∈ Ioo (T - 1) (T + 1) := ⟨by linarith, by linarith⟩
    unfold lowerTrack
    rw [moving_profile_local_tails W forward T hT hr]
    exact lowerTrack_zero G edge hRef Up hUp W a forward (stripParameter r)
  cases forward with
  | true =>
    -- Both ends of the outgoing-based round trip are the original outgoing brane.
    have hBase : NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a true chordStart = L₀_out.support := by
      simpa only [ite_true] using Kplus.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord A L₀_out.support L₁.support :=
      ⟨input.val, hBase ▸ input.property.1, input.property.2.1, input.property.2.2.1,
        input.property.2.2.2⟩
    let output' : HamiltonianChord A L₀_out.support L₁.support :=
      ⟨output.val, hBase ▸ output.property.1, output.property.2.1, output.property.2.2.1,
        output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := outgoing input' false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := outgoing output' true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag false hExactPos
        (fun r hr ↦ (hLowTail r (Or.inr hr)).trans hBase)
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag true hExactNeg
        (fun r hr ↦ (hLowTail r (Or.inl hr)).trans hBase)
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        Wp.rate_pos Wn.rate_pos hp_jets hn_jets⟩
  | false =>
    -- Both ends of the incoming-based round trip are the original incoming brane.
    have hBase : NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp W a false chordStart = L₀_in.support := by
      simpa only [Bool.false_eq_true, ite_false] using
        Kplus.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord A L₀_in.support L₁.support :=
      ⟨input.val, hBase ▸ input.property.1, input.property.2.1, input.property.2.2.1,
        input.property.2.2.2⟩
    let output' : HamiltonianChord A L₀_in.support L₁.support :=
      ⟨output.val, hBase ▸ output.property.1, output.property.2.1, output.property.2.2.1,
        output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := incoming input' false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := incoming output' true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag false hExactPos
        (fun r hr ↦ (hLowTail r (Or.inr hr)).trans hBase)
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag true hExactNeg
        (fun r hr ↦ (hLowTail r (Or.inl hr)).trans hBase)
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        Wp.rate_pos Wn.rate_pos hp_jets hn_jets⟩

end ActualRates

section RetainedRates

variable {U : Set (Dart E → UnitSphere)}
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b

/-- The retained buffered member supplies the exact rates for the actual
moving relative continuation family.  The original common weight and both
complete endpoint paths are unchanged. -/
theorem movingRelativeContinuation_fullEndJets_of_retainedRates {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    {forward : Bool}
    (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ) (T : ℝ) (c : Λ × Λ)
    {input output : HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus T c)
      (lowerTrack G edge hRef Up hUp WB a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  exact movingRelativeContinuation_fullEndJets_of_actualRates hRef Up hUp WB s
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g out ↦ (outgoing p b g).2 out)
    (fun g out ↦ (incoming p b g).2 out) Kplus Kminus bplus bminus T c u

end RetainedRates

end JainFirst.Pairwise.NativeRelativeContinuationMoving
