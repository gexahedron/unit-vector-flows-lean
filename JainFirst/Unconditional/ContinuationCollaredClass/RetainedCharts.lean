module

public import JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication

/-!
# Geometry retained with the original continuation cap charts

The endpoint-rate witnesses choose their charts once, before the continuation
parameter, solution, relative family or neck.  The strengthened handoffs below
keep the centre, target ball and both linear boundary images of those very
charts together with the existing radial and full-product cap constructions.
No independently selected chart is identified with a prior choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Floer.V4 ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Centred linear-boundary geometry of a prescribed chart.  The chart is a
parameter, so this record cannot replace it by a second existential choice. -/
structure CenteredBoundaryGeometry
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (x : M) (L₀ L₁ : Set M) where
  lowerPlane : Submodule ℝ V
  upperPlane : Submodule ℝ V
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset_target : ball (0 : V) radius ⊆ ψ.target
  center_mem : x ∈ ψ.source
  center_eq_zero : ψ x = 0
  lower_image : ψ.toOpenPartialHomeomorph.IsImage L₀ lowerPlane
  upper_image : ψ.toOpenPartialHomeomorph.IsImage L₁ upperPlane

section RateWitness

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {A : StripData form}
  {N₀ N₁ : Type} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {out : Bool} {p : N₀} {q : N₁}

/-- Forget only quantitative decay data from this exact retained witness. -/
def CenteredBoundaryGeometry.ofRate
    (W : ZeroHEndRateWitness n A j₀ j₁ out p q) :
    CenteredBoundaryGeometry W.ψ (j₀ p) (range j₀) (range j₁) where
  lowerPlane := boundaryPlane n
  upperPlane := W.P₁
  radius := W.r
  radius_pos := W.hr
  ball_subset_target := W.hball
  center_mem := W.hx
  center_eq_zero := W.hcenter
  lower_image := W.hside₀
  upper_image := W.hside₁

/-- Read the original full-end centre and physical labels without altering
any chart, radius, or linear boundary plane of the retained witness. -/
def CenteredBoundaryGeometry.ofRateAt
    (W : ZeroHEndRateWitness n A j₀ j₁ out p q)
    {x : M} {L₀ L₁ : Set M}
    (hx : j₀ p = x) (h₀ : range j₀ = L₀) (h₁ : range j₁ = L₁) :
    CenteredBoundaryGeometry W.ψ x L₀ L₁ :=
  hx ▸ h₀ ▸ h₁ ▸ CenteredBoundaryGeometry.ofRate W

end RateWitness

end JainFirst.Unconditional.ContinuationCollaredClass

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Unconditional.ContinuationCollaredClass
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
def EndpointCapChartsWithGeometry : Prop :=
  ∃ (n : ℕ)
    (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
    Nonempty (CenteredBoundaryGeometry ψminus (output.val chordStart)
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) ∧
    Nonempty (CenteredBoundaryGeometry ψplus (input.val chordStart)
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
      (upperBrane edge hR s).support) ∧
    ∀ (c : HilbertParameters)
      (u : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB axes forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
      u.EndpointCapsAtCharts ψminus ψplus 0 1

/-- The literal exact endpoint equations and protected rate witnesses
construct the caps. No cap chart, convergence or endpoint reselection is
an additional premise. -/
theorem selectedContinuation_endpointCapChartsWithGeometry_of_actualRates {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (outgoing : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR)
      (a := axes) hRef Up hUp s Datum
      (contDiff_cylindricalTestProfile WB.H (WB.C + 1)) δ)
    (incoming : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR)
      (a := axes) hRef Up hUp s Datum
      (contDiff_cylindricalTestProfile WB.H (-WB.C - 2)) δ) :
    EndpointCapChartsWithGeometry hRef Up hUp WB s K input output := by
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
    refine ⟨_, Wn.ψ, Wp.ψ,
      ⟨CenteredBoundaryGeometry.ofRateAt Wn hpn hNegEq.symm rfl⟩,
      ⟨CenteredBoundaryGeometry.ofRateAt Wp hpp hPosEq.symm rfl⟩, ?_⟩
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
    refine ⟨_, Wn.ψ, Wp.ψ,
      ⟨CenteredBoundaryGeometry.ofRateAt Wn hpn hNegEq.symm rfl⟩,
      ⟨CenteredBoundaryGeometry.ofRateAt Wp hpp hPosEq.symm rfl⟩, ?_⟩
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
theorem selectedContinuation_endpointCapChartsWithGeometry_of_originalPacketWeight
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
    EndpointCapChartsWithGeometry hRef Up hUp WB s K input output := by
  obtain ⟨_, _, _, _, _, hOutgoing, hIncoming, _, _, _, _⟩ := hWeight
  exact selectedContinuation_endpointCapChartsWithGeometry_of_actualRates hRef Up hUp WB s K input output
    (retainedData_hamiltonian_zero hQ W s p b)
    (fun g out ↦ ((hOutgoing s) p b g).2 out)
    (fun g out ↦ ((hIncoming s he) p b g).2 out)

end RetainedMember

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Unconditional.ContinuationCollaredClass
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
def SameEndpointCapChartsWithGeometry (A : StripData σ) (L U : Set Target)
    (input output : C(ChordInterval, Target)) : Prop :=
  ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
    Target (BoundaryCoordinates n) ∞),
    Nonempty (CenteredBoundaryGeometry ψminus (output chordStart) L U) ∧
    Nonempty (CenteredBoundaryGeometry ψplus (input chordStart) L U) ∧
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
theorem sameEndpointCapChartsWithGeometry_of_actualRates {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (hRates : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR)
      (a := axes) hRef Up hUp s Datum hp δ)
    (input output : HamiltonianChord Datum (LB).support (UB).support) :
    SameEndpointCapChartsWithGeometry Datum (LB).support (UB).support input.val output.val := by
  obtain ⟨pp, qp, hpp, _, Wp, _⟩ := hRates input false
  obtain ⟨pn, qn, hpn, _, Wn, _⟩ := hRates output true
  refine ⟨_, Wn.ψ, Wp.ψ,
    ⟨CenteredBoundaryGeometry.ofRateAt Wn hpn rfl rfl⟩,
    ⟨CenteredBoundaryGeometry.ofRateAt Wp hpp rfl rfl⟩, ?_⟩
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
theorem selectedRoundTrip_endpointCapChartsWithGeometry_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    SameEndpointCapChartsWithGeometry Datum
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
    have hCaps := sameEndpointCapChartsWithGeometry_of_actualRates hRef Up hUp s hp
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
    have hCaps := sameEndpointCapChartsWithGeometry_of_actualRates hRef Up hUp s hp
      (retainedData_hamiltonian_zero hQ W s p b)
      (fun g out ↦ ((hIncoming s he) p b g).2 out) input' output'
    simpa only [hEq] using hCaps

end SelectedRoundTrip

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Unconditional.ContinuationCollaredClass
open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

section Selected

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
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
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)

/-- Complete geometric endpoint caps for every actual selected comparison
solution, at the same retained member and packet weight. The two charts
precede the auxiliary parameter and all solutions. -/
theorem selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight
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
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      Nonempty (CenteredBoundaryGeometry ψminus (output.val chordStart)
        (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
        (upperBrane edge hR s).support) ∧
      Nonempty (CenteredBoundaryGeometry ψplus (input.val chordStart)
        (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish)
        (upperBrane edge hR s).support) ∧
      ∀ (c : HilbertParameters)
        (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        Nonempty (FullProductEndpointCaps WB forward u LowerFibre
          (upperBrane edge hR s).support ψminus ψplus) := by
  obtain ⟨n, ψminus, ψplus, hminus, hplus, hCaps⟩ :=
    selectedContinuation_endpointCapChartsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n, ψminus, ψplus, hminus, hplus, fun c u ↦ ?_⟩
  exact fullProductEndpointCaps_of_radial WB forward u LowerFibre
    (upperBrane edge hR s).support ψminus ψplus
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) output)
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) input)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (hCaps c u)

end Selected

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Unconditional.ContinuationCollaredClass
open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

section Family

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι
local notation "endClock" => movingBoundaryClock forward chordStart

/-- One chart pair works for every same-endpoint family and arbitrary
neck-dependent clocks and thresholds. Data and clock readbacks are kept
explicit so that no actual relative-homotopy producer is silently replaced. -/
def SameEndFullProductCapChartsWithGeometry (A : StripData σ)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set M)
    (input output : C(ChordInterval, M)) : Prop :=
  ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
    M (BoundaryCoordinates n) ∞),
    Nonempty (CenteredBoundaryGeometry ψminus (output chordStart)
      (cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) U) ∧
    Nonempty (CenteredBoundaryGeometry ψplus (input chordStart)
      (cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) U) ∧
    ∀ (P : Type) (data : P → ContinuationData σ)
      (lower upper : P → ChordInterval → Set M)
      (clock : P → ℝ → ℝ) (cutMinus cutPlus : P → ℝ),
      (∀ p, ∀ᶠ r in atBot, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atTop, (data p).AgreesOnSlice A r) →
      (∀ p, ∀ᶠ r in atBot, lower p (stripParameter r) =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, ∀ᶠ r in atTop, lower p (stripParameter r) =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, lower p chordStart =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p, lower p chordFinish =
        cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) →
      (∀ p c, upper p c = U) →
      (∀ p a, a ≤ cutMinus p → clock p a = endClock) →
      (∀ p a, cutPlus p ≤ a → clock p a = endClock) →
      ∀ (p : P) (u : ContinuationStrip (data p) (lower p) (upper p) input output),
        Nonempty (SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
          (clock p) (cutMinus p) (cutPlus p))

/-- Promote the already fixed raw chart family to the exact full-path
caps for every equal-end clock. -/
theorem sameEndFullProductCapChartsWithGeometry_of_radialCharts
    (A : StripData σ) (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (U : Set M) (input output : C(ChordInterval, M))
    (hMinus : ∀ t, output t = output chordStart)
    (hPlus : ∀ t, input t = input chordStart)
    (hCharts : SameEndpointCapChartsWithGeometry A
      (cobordismFixedBoundaryLower (movingProfile W forward chordStart) L) U input output) :
    SameEndFullProductCapChartsWithGeometry W forward A L U input output := by
  obtain ⟨n, ψminus, ψplus, hminus, hplus, hCaps⟩ := hCharts
  refine ⟨n, ψminus, ψplus, hminus, hplus, ?_⟩
  intro P data lower upper clock cutMinus cutPlus hdataMinus hdataPlus
    hlowerMinus hlowerPlus hlowerMinusEnd hlowerPlusEnd hupper hclockMinus hclockPlus p u
  exact sameEndFullProductEndpointCaps_of_radial W forward u L U ψminus ψplus
    (clock p) (cutMinus p) (cutPlus p) hMinus hPlus
    (hlowerMinusEnd p) (hlowerPlusEnd p) (hupper p chordStart) (hupper p chordFinish)
    (hclockMinus p) (hclockPlus p)
    (hCaps P data lower upper hdataMinus hdataPlus hlowerMinus hlowerPlus
      hlowerMinusEnd hlowerPlusEnd hupper p (cutMinus p) (cutPlus p) u)

end Family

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
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)

/-- The actual selected packet supplies one chart pair for the full-path
endpoint caps of every round-trip family retaining those exact endpoints.
The original datum, full chords and weight are unchanged for all necks. -/
theorem selectedRoundTrip_fullEndpointCapChartsWithGeometry_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart)
      (upperBrane edge hR s).support) :
    SameEndFullProductCapChartsWithGeometry WB forward Datum LowerFibre
      (upperBrane edge hR s).support input.val output.val := by
  exact sameEndFullProductCapChartsWithGeometry_of_radialCharts WB forward Datum LowerFibre
    (upperBrane edge hR s).support input.val output.val
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) output)
    (Native.Gluing.chord_constant_of_zeroHamiltonian Datum
      (retainedData_hamiltonian_zero hQ W s p b) input)
    (selectedRoundTrip_endpointCapChartsWithGeometry_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output)

end SelectedRoundTrip

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
