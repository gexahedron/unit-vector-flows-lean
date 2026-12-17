module

public import JainFirst.Pairwise.NativeContinuationEndpointCapsSelected

/-!
# Fixed endpoint charts through arbitrary continuation families

The endpoint member, full chords and two Darboux charts are fixed before
all family indices. The family may have arbitrary tail thresholds; in
particular those thresholds may tend to infinity with a neck length.
Only the literal autonomous-tail and boundary-track readbacks are needed.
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

section Family

variable {ι : Type} [Fintype ι]

local notation "Target" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι

/-- Charts for every family preserving these exact autonomous endpoints.
The charts precede the index type, all data and tracks, all cut thresholds,
and all solutions. No assertion identifies a new family with the paper's
relative homotopy; that identification is a separate literal readback. -/
def SameEndpointCapCharts (A : StripData σ) (L U : Set Target)
    (input output : C(ChordInterval, Target)) : Prop :=
  ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
    Target (BoundaryCoordinates n) ∞),
    ∀ (P : Type) (data : P → ContinuationData σ)
      (lower upper : P → ChordInterval → Set Target),
      (∀ p, ∀ᶠ r in atBot, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atTop, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atBot, lower p (stripParameter r) = L) →
      (∀ p, ∀ᶠ r in atTop, lower p (stripParameter r) = L) →
      (∀ p, lower p chordStart = L) →
      (∀ p, lower p chordFinish = L) →
      (∀ p c, upper p c = U) →
      ∀ (p : P) (cutMinus cutPlus : ℝ)
        (u : ContinuationStrip (data p) (lower p) (upper p) input output),
        u.EndpointCapsAtCharts ψminus ψplus cutMinus cutPlus

end Family

section OriginalBrane

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] {axes : Dart E → Vec3}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile)

local notation "LB" => lowerBrane G φ edge (originalHeightData hRef Up hUp axes (∅, false)) hp
local notation "UB" => upperBrane edge hR s

/-- The actual original endpoint rates choose the two charts once for all
families and all neck lengths with those same full endpoint paths. -/
theorem sameEndpointCapCharts_of_actualRates {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (hRates : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR)
      (a := axes) hRef Up hUp s Datum hp δ)
    (input output : HamiltonianChord Datum (LB).support (UB).support) :
    SameEndpointCapCharts Datum (LB).support (UB).support input.val output.val := by
  obtain ⟨pp, qp, hpp, _, Wp, _⟩ := hRates input false
  obtain ⟨pn, qn, hpn, _, Wn, _⟩ := hRates output true
  refine ⟨_, Wn.ψ, Wp.ψ, ?_⟩
  intro P data lower upper hdataMinus hdataPlus hlowerMinus hlowerPlus
    hlowerMinusEnd hlowerPlusEnd hupper p cutMinus cutPlus u
  exact u.endpointCapsAtCharts_of_witnesses
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
    Wn Wp (hdataMinus p) (hdataPlus p)
    (fun t ↦ (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero output t).trans hpn.symm)
    (fun t ↦ (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero input t).trans hpp.symm)
    (by simpa only [BraneData.support] using hlowerMinus p)
    (by simpa only [BraneData.support] using hlowerPlus p)
    (by simpa only [BraneData.support] using hlowerMinusEnd p)
    (by simpa only [BraneData.support] using hlowerPlusEnd p)
    (by simpa only [BraneData.support] using hupper p) cutMinus cutPlus

end OriginalBrane

section SelectedRoundTrip

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b

/-- The two original round-trip directions retain the same selected
member, packet weight and starting brane. Charts are chosen before every
family, so arbitrary long translated tails require no chart reselection. -/
theorem selectedRoundTrip_endpointCapCharts_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    SameEndpointCapCharts Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support input.val output.val := by
  obtain ⟨_, _, _, _, _, hOutgoing, hIncoming, _, _, _, _⟩ := hWeight
  cases forward with
  | true =>
    let hp : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let LB := lowerBrane G φ edge (originalHeightData hRef Up hUp axes (∅, false)) hp
    have hEq : movingLowerTrack G edge hRef Up hUp WB axes true chordStart = LB.support := by
      simpa only [ite_true] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord Datum LB.support (upperBrane edge hR s).support :=
      ⟨input.val, hEq ▸ input.property.1, input.property.2.1,
        input.property.2.2.1, input.property.2.2.2⟩
    let output' : HamiltonianChord Datum LB.support (upperBrane edge hR s).support :=
      ⟨output.val, hEq ▸ output.property.1, output.property.2.1,
        output.property.2.2.1, output.property.2.2.2⟩
    have hCaps := sameEndpointCapCharts_of_actualRates hRef Up hUp s hp
      (retainedData_hamiltonian_zero hQ W s p b)
      (fun g out ↦ ((hOutgoing s) p b g).2 out) input' output'
    simpa only [hEq] using hCaps
  | false =>
    let hp : ContDiff ℝ ∞ (WB).incomingProfile :=
      contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
    let LB := lowerBrane G φ edge (originalHeightData hRef Up hUp axes (∅, false)) hp
    have hEq : movingLowerTrack G edge hRef Up hUp WB axes false chordStart = LB.support := by
      simpa only [Bool.false_eq_true, ite_false] using K.lower_negative_collar chordStart (Or.inl rfl)
    let input' : HamiltonianChord Datum LB.support (upperBrane edge hR s).support :=
      ⟨input.val, hEq ▸ input.property.1, input.property.2.1,
        input.property.2.2.1, input.property.2.2.2⟩
    let output' : HamiltonianChord Datum LB.support (upperBrane edge hR s).support :=
      ⟨output.val, hEq ▸ output.property.1, output.property.2.1,
        output.property.2.2.1, output.property.2.2.2⟩
    have hCaps := sameEndpointCapCharts_of_actualRates hRef Up hUp s hp
      (retainedData_hamiltonian_zero hQ W s p b)
      (fun g out ↦ ((hIncoming s he) p b g).2 out) input' output'
    simpa only [hEq] using hCaps

end SelectedRoundTrip

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
