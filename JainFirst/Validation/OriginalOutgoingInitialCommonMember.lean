module

public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection
public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual
public import JainFirst.Pairwise.OutgoingSelectedFrame
public import JainFirst.Unconditional.ContinuationData.CompactPairs
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
import JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint

/-!
# Add the two literal outgoing families to the original initial fixed-member choice

The accepted nine-case predicate and weight are unchanged. Only the extra
proper-stage requirements are added to the SAME countable residual intersection.
The B-end spectral and signed-jet supplier V29 is private and unvalidated.
This is prospective; it does not strengthen any already chosen member.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalGraph
open GraphCoefficients.NativeVertexSupport NativeCylindricalMemberCapAssembly
  NativeCylindricalCommonWeightPicker Unconditional.CylindricalEndData
  Unconditional.CylindricalEndData.Boundary Unconditional.CylindricalAlignedMembers
open NativeSelectedContinuationFredholm
open Unconditional.ContinuationNearbyCoordinates GraphCoefficients Floer.V4.UpperTransport
open JainFirst.Validation.OriginalCompactOutgoingUpper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "D" => Dart E
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Λ" => HilbertParameters
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Jet" => Feature × ((ℝ × ℝ) →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance outgoingInitialChoiceFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ ((D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → Vec3)) :=
    ContinuousLinearMap.finiteDimensional
  infer_instance

local instance outgoingInitialChoiceJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
  (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
variable {ordinaryAxes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ}

/-- The literal physical outgoing datum B of the held ordinary member, at
the inserted-edge stage. It is not the selected cylindrical datum. -/
abbrev outgoingFixedMemberImage (P : OrdinaryStageFamily G φ ordinaryAxes F aL)
    (s : Finset E) : StripData σ :=
  let held : StripData (sphereProductForm (Dart E)) := P.data (insert edge s)
  let motion : StripData (sphereProductForm (Dart E)) :=
    JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy hR
      (Fact.out (p := R < 1 / 8)) edge held
  JainFirst.Floer.V4.UpperTransport.upperFrameData (form := sphereProductForm (Dart E))
    motion held (sphereProductForm_isSymplectic (Dart E))

/-- Same native full endpoints, labelled rails, weighted state and
readout-geometry existential as in the accepted initial selector. -/
def OutgoingFixedFamilyRegularWithReadout (s : Finset E)
    {Pminus Pplus : StripData σ} (K : CompactContinuationFamily Pminus Pplus)
    (δ : ℝ) (b : Λ) : Prop :=
  ∀ (input : HamiltonianChord Pplus G.vertexConstraint (Y (insert edge s, true)).support)
    (output : HamiltonianChord Pminus G.vertexConstraint (Y (insert edge s, true)).support),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y (insert edge s, true)).support) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (insert edge s, true)).support)
        (fun _ ↦ X) (fun _ ↦ Y (insert edge s, true)) input.val output.val
        (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map)

variable (hQ : EndMembers G φ edge hRef Up hUp hR a U Q) (W : NativeCylindricalTestWindow hR)
  (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (p : Λ)
  {δ : ℝ}

local notation "BOut" s:max => outgoingFixedMemberImage G φ edge (hR := hR) P s

/-- The two prescribed directions are regular on a common residual set,
on the original full-chord types and at the original delta. -/
theorem residual_outgoing_fixedMembersWithReadout
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (s : Finset E)
    (RO : CompactContinuationFamily (Q.data p (insert edge s, true)) (BOut s))
    (IO : CompactContinuationFamily (BOut s) (Q.data p (insert edge s, true))) :
    ∀ᶠ b in residual Λ,
      OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s RO δ b ∧
      OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s IO δ b := by
  obtain ⟨_, _, _, hSpec, hRate, _, _, _, _, _, hEnds⟩ := hWeight
  obtain ⟨hMoved, jMoved⟩ :=
    outgoing_upper_spectra_and_jets G φ hR small edge s P (hEnds.1.2.2.1 P)
  obtain ⟨_, hAux⟩ := hSpec p
  have jAux := selectedCompactEndpointEndJets G φ edge hRate p (insert edge s, true)
  letI : (X).model.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))).Boundaryless
  letI : IsManifold (X).model ∞ (X).carrier := (Floer.V4.graphBranes_valid G φ _).1
  letI : (Y (insert edge s, true)).model.Boundaryless :=
    inferInstanceAs (nativeStageModel (insert edge s)).Boundaryless
  letI : IsManifold (Y (insert edge s, true)).model ∞ (Y (insert edge s, true)).carrier :=
    (nativeTraceEndStageBrane_valid hR small edge (insert edge s, true)).1
  letI : Finite (HamiltonianChord (BOut s) G.vertexConstraint (Y (insert edge s, true)).support) := by
    have hUpper : (Y (insert edge s, true)).support =
        nativeTraceEndUpperSupport hR small edge (endIndex edge s 0) :=
      (nativeTraceEndStageBrane_support hR small edge (insert edge s, true)).trans
        (nativeTraceEndUpperSupport_eq_range hR small edge (endIndex edge s 0)).symm
    rw [hUpper]
    letI : Finite (HamiltonianChord (P.data (insert edge s)) G.vertexConstraint (edgeStage (insert edge s))) :=
      chordFiniteness G φ ordinaryAxes F aL P (insert edge s)
    obtain ⟨r, _, _, _⟩ :=
      outgoing_graph_exponents_with_representatives G φ hR small edge s (P.data (insert edge s))
    exact Finite.of_equiv _ r
  letI : Finite (HamiltonianChord (Q.data p (insert edge s, true)) G.vertexConstraint
      (Y (insert edge s, true)).support) := by
    rw [nativeTraceEndStageBrane_support]
    exact selectedCompact_chords_finite G φ edge hQ p (insert edge s, true)
  have hRO : ∀ᶠ b in residual Λ, OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s RO δ b := by
    apply eventually_countable_forall.2
    intro input
    apply eventually_countable_forall.2
    intro output
    obtain ⟨_, _, _, hδB, _, hB⟩ := hMoved input
    exact residual_braneCompactContinuation_regular_withReadoutGeometry X (Y (insert edge s, true))
      (Floer.V4.graphBranes_valid G φ _).2.1
      (nativeTraceEndStageBrane_valid hR small edge (insert edge s, true)).2.1
      RO.family (graphBranes_support G φ Floer.V2.Label.vertex) rfl input output
      hδB (hAux (insert edge s, true) output).1 hB (hAux (insert edge s, true) output).2.1
      (fun b u ↦ fullEndJets_of_endpointSuppliers jAux jMoved (sm := 0) (sp := 1)
        (RO.family.exact_negative b) (RO.family.exact_positive b)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (input := input) (output := output) u)
  have hIO : ∀ᶠ b in residual Λ, OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s IO δ b := by
    apply eventually_countable_forall.2
    intro input
    apply eventually_countable_forall.2
    intro output
    obtain ⟨_, _, _, hδB, _, hB⟩ := hMoved output
    exact residual_braneCompactContinuation_regular_withReadoutGeometry X (Y (insert edge s, true))
      (Floer.V4.graphBranes_valid G φ _).2.1
      (nativeTraceEndStageBrane_valid hR small edge (insert edge s, true)).2.1
      IO.family (graphBranes_support G φ Floer.V2.Label.vertex) rfl input output
      (hAux (insert edge s, true) input).1 hδB (hAux (insert edge s, true) input).2.1 hB
      (fun b u ↦ fullEndJets_of_endpointSuppliers jMoved jAux (sm := 0) (sp := 1)
        (IO.family.exact_negative b) (IO.family.exact_positive b)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (input := input) (output := output) u)
  exact hRO.and hIO

/-- Construct both literal compact directions first. One choice in the
original ball then satisfies every old problem and both directions at
every proper stage. Neither original datum nor any old problem is reselected. -/
theorem exists_oneInitialMember_for_paperContinuations_and_outgoing_mem_ball
    {ι : Type} [Countable ι]
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (centre : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ (RO : ∀ s : {s : Finset E // edge ∉ s},
          CompactContinuationFamily (Q.data p (insert edge s.val, true)) (BOut s.val))
      (IO : ∀ s : {s : Finset E // edge ∉ s},
          CompactContinuationFamily (BOut s.val) (Q.data p (insert edge s.val, true)))
      (b : Λ), b ∈ Metric.ball centre r ∧
      (∀ i, PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL (problems i) δ b) ∧
      ∀ s : {s : Finset E // edge ∉ s},
        OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s.val (RO s) δ b ∧
        OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s.val (IO s) δ b := by
  classical
  let RO (s : {s : Finset E // edge ∉ s}) :
      CompactContinuationFamily (Q.data p (insert edge s.val, true)) (BOut s.val) :=
    Classical.choice (exists_compactContinuationFamily _ _)
  let IO (s : {s : Finset E // edge ∉ s}) :
      CompactContinuationFamily (BOut s.val) (Q.data p (insert edge s.val, true)) :=
    Classical.choice (exists_compactContinuationFamily _ _)
  let Req : ι ⊕ {s : Finset E // edge ∉ s} → Λ → Prop :=
    fun j b ↦ match j with
    | .inl i => PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL (problems i) δ b
    | .inr s =>
        OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s.val (RO s) δ b ∧
        OutgoingFixedFamilyRegularWithReadout G φ edge (hR := hR) s.val (IO s) δ b
  have hReq (j : ι ⊕ {s : Finset E // edge ∉ s}) : ∀ᶠ b in residual Λ, Req j b := by
    cases j with
    | inl i =>
        exact residual_paperContinuation_regular_withReadoutGeometry hQ W ordinaryAxes F aL hWeight (problems i)
    | inr s =>
        exact residual_outgoing_fixedMembersWithReadout (G := G) (φ := φ) (edge := edge)
          (hQ := hQ) (W := W) (P := P) (p := p) hWeight s.val (RO s) (IO s)
  obtain ⟨b,hb,hAll⟩ := exists_commonRegularParameter_mem_ball Req hReq centre hr
  exact ⟨RO,IO,b,hb,fun i ↦ hAll (.inl i),fun s ↦ hAll (.inr s)⟩

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_outgoing_fixedMembersWithReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_outgoing_fixedMembersWithReadout

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_oneInitialMember_for_paperContinuations_and_outgoing_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_oneInitialMember_for_paperContinuations_and_outgoing_mem_ball

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
