module

public import JainFirst.Pairwise.NativeContinuationEndpointCaps
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# Endpoint charts for the original selected cylindrical continuation

Choose the two charts from the retained endpoint rate witnesses before the
auxiliary continuation parameter and before every solution. Both directions
keep the same member datum, original full chords and fixed packet weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationWeight GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
  NativeCylindricalMemberCapAssembly NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] {axes : Dart E → Vec3}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))

section ActualFamily

variable
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (WB : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))} {forward : Bool}
  (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
  (input : HamiltonianChord Datum
    (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
    (upperBrane edge hR s).support)
  (output : HamiltonianChord Datum
    (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
    (upperBrane edge hR s).support)

/-- One pair of original endpoint charts precedes every auxiliary parameter
and every strip with the prescribed full ends. The cap maps themselves are
the literal radial contractions of each actual strip in those same charts. -/
def EndpointCapCharts : Prop :=
  ∃ (n : ℕ)
    (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
    ∀ (c : HilbertParameters)
      (u : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB axes forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
      u.EndpointCapsAtCharts ψminus ψplus 0 1

/-- The literal exact endpoint equations and protected rate witnesses
construct the caps. No cap chart, convergence or endpoint reselection is
an additional premise. -/
theorem selectedContinuation_endpointCapCharts_of_actualRates {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (outgoing : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR)
      (a := axes) hRef Up hUp s Datum
      (contDiff_cylindricalTestProfile WB.H (WB.C + 1)) δ)
    (incoming : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR)
      (a := axes) hRef Up hUp s Datum
      (contDiff_cylindricalTestProfile WB.H (-WB.C - 2)) δ) :
    EndpointCapCharts hRef Up hUp WB s K input output := by
  let hA := SmoothTwoForm.IsSymplectic.prod
    cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic RD)
  let hprofOut : ContDiff ℝ ∞ WB.outgoingProfile :=
    contDiff_cylindricalTestProfile WB.H (WB.C + 1)
  let hprofIn : ContDiff ℝ ∞ WB.incomingProfile :=
    contDiff_cylindricalTestProfile WB.H (-WB.C - 2)
  let P₀ := originalHeightData hRef Up hUp axes (∅, false)
  let Lout := lowerBrane G φ edge P₀ hprofOut
  let Lin := lowerBrane G φ edge P₀ hprofIn
  let Lupper := upperBrane edge hR s
  have hdataMinus (c : HilbertParameters) : ∀ᶠ r in atBot,
      (K.family.data c).AgreesOnSlice Datum r := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
    unfold ContinuationData.AgreesOnSlice
    exact ⟨(K.family.exact_negative c).hamiltonian r hr,
      (K.family.exact_negative c).complexStructure r hr⟩
  have hdataPlus (c : HilbertParameters) : ∀ᶠ r in atTop,
      (K.family.data c).AgreesOnSlice Datum r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    unfold ContinuationData.AgreesOnSlice
    exact ⟨(K.family.exact_positive c).hamiltonian r hr,
      (K.family.exact_positive c).complexStructure r hr⟩
  have hinput (t : ChordInterval) : input.val t = input.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero input t
  have houtput (t : ChordInterval) : output.val t = output.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero output t
  cases forward with
  | true =>
    have hPosEq : movingLowerTrack G edge hRef Up hUp WB axes true chordFinish = Lin.support := by
      simpa only [ite_true] using K.lower_positive_collar chordFinish (Or.inl rfl)
    have hNegEq : movingLowerTrack G edge hRef Up hUp WB axes true chordStart = Lout.support := by
      simpa only [ite_true] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord Datum Lin.support Lupper.support :=
      ⟨input.val, hPosEq ▸ input.property.1, input.property.2.1,
        input.property.2.2.1, input.property.2.2.2⟩
    let output' : HamiltonianChord Datum Lout.support Lupper.support :=
      ⟨output.val, hNegEq ▸ output.property.1, output.property.2.1,
        output.property.2.2.1, output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, _, Wp, _⟩ := incoming input' false
    obtain ⟨pn, qn, hpn, _, Wn, _⟩ := outgoing output' true
    refine ⟨_, Wn.ψ, Wp.ψ, ?_⟩
    intro c u
    apply u.endpointCapsAtCharts_of_witnesses hA.isNondegenerate Wn Wp
      (hdataMinus c) (hdataPlus c)
      (fun t ↦ (houtput t).trans hpn.symm)
      (fun t ↦ (hinput t).trans hpp.symm) _ _ hNegEq hPosEq (fun _ ↦ rfl) 0 1
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
      simpa only [ite_true, BraneData.support] using K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      simpa only [ite_true, BraneData.support] using K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)
  | false =>
    have hPosEq : movingLowerTrack G edge hRef Up hUp WB axes false chordFinish = Lout.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_positive_collar chordFinish (Or.inl rfl)
    have hNegEq : movingLowerTrack G edge hRef Up hUp WB axes false chordStart = Lin.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord Datum Lout.support Lupper.support :=
      ⟨input.val, hPosEq ▸ input.property.1, input.property.2.1,
        input.property.2.2.1, input.property.2.2.2⟩
    let output' : HamiltonianChord Datum Lin.support Lupper.support :=
      ⟨output.val, hNegEq ▸ output.property.1, output.property.2.1,
        output.property.2.2.1, output.property.2.2.2⟩
    obtain ⟨pp, qp, hpp, _, Wp, _⟩ := outgoing input' false
    obtain ⟨pn, qn, hpn, _, Wn, _⟩ := incoming output' true
    refine ⟨_, Wn.ψ, Wp.ψ, ?_⟩
    intro c u
    apply u.endpointCapsAtCharts_of_witnesses hA.isNondegenerate Wn Wp
      (hdataMinus c) (hdataPlus c)
      (fun t ↦ (houtput t).trans hpn.symm)
      (fun t ↦ (hinput t).trans hpp.symm) _ _ hNegEq hPosEq (fun _ ↦ rfl) 0 1
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
      simpa only [Bool.false_eq_true, ite_false, BraneData.support] using
        K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      simpa only [Bool.false_eq_true, ite_false, BraneData.support] using
        K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)

end ActualFamily

section RetainedMember

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b

/-- The original common packet weight already contains all end geometry
needed for the endpoint caps. It is not shrunk or selected a second time. -/
theorem selectedContinuation_endpointCapCharts_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
      (upperBrane edge hR s).support)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    EndpointCapCharts hRef Up hUp WB s K input output := by
  obtain ⟨_, _, _, _, _, hOutgoing, hIncoming, _, _, _, _⟩ := hWeight
  exact selectedContinuation_endpointCapCharts_of_actualRates hRef Up hUp WB s K input output
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g out ↦ ((hOutgoing s) p b g).2 out)
    (fun g out ↦ ((hIncoming s he) p b g).2 out)

end RetainedMember

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
