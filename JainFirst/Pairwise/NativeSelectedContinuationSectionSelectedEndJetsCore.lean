module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Unconditional.ContinuationEndJets.CylindricalContinuation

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
  JainFirst.Unconditional.ContinuationWeight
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

variable
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (Up : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUp : ∀ i, (sphereProductForm (Dart E)).Compatible (Up i))
  (WB : NativeCylindricalTestWindow hR) (s : Finset E)
  {Datum : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}

local instance continuationSelectedEndJetsCoreTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance continuationSelectedEndJetsCoreTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The rate projection of the retained end certificate, on the given
member datum, containing no Fredholm-assumption or substituted chord. -/
def ActualComparisonEndRates
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile) (δ : ℝ) : Prop :=
  let LB := lowerBrane G φ edge (originalHeightData hRef Up hUp a (∅, false)) hp
  let UB := upperBrane edge hR s
  ∀ (g : HamiltonianChord A LB.support UB.support) (out : Bool),
    ∃ (x : LB.carrier) (y : UB.carrier)
      (_ : LB.embedding x = g.val chordStart)
      (_ : UB.embedding y = g.val chordStart)
      (W : ZeroHEndRateWitness (Module.finrank ℝ LB.modelSpace) A LB.embedding UB.embedding out x y),
      δ < W.rate

/-- Read the actual ordered positive and negative continuation tails of this
selected family directly from its protected exact endpoint rate witnesses. -/
theorem selectedContinuation_fullEndJets_of_actualRates {δ : ℝ}
    (hZero : ∀ t x, Datum.hamiltonian (t, x) = 0)
    (outgoing : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR) (a := a)
      hRef Up hUp s Datum (contDiff_cylindricalTestProfile WB.H (WB.C + 1)) δ)
    (incoming : ActualComparisonEndRates (G := G) (φ := φ) (edge := edge) (hR := hR) (a := a)
      hRef Up hUp s Datum (contDiff_cylindricalTestProfile WB.H (-WB.C - 2)) δ)
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (c : HilbertParameters)
    {input : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp WB a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord Datum (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data c) (movingLowerTrack G edge hRef Up hUp WB a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  let hA := SmoothTwoForm.IsSymplectic.prod
    cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic (RemainingDart edge))
  let A := Datum
  let hprof_out : ContDiff ℝ ∞ (WB).outgoingProfile := contDiff_cylindricalTestProfile WB.H (WB.C + 1)
  let hprof_in : ContDiff ℝ ∞ (WB).incomingProfile := contDiff_cylindricalTestProfile WB.H (-WB.C - 2)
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
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := incoming input' false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := outgoing output' true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag false (s₀ := 1)
        (K.family.exact_positive c)
        (fun r hr ↦ by simpa only [ite_true] using K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag true (s₀ := 0)
        (K.family.exact_negative c)
        (fun r hr ↦ by simpa only [ite_true] using K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        Wp.rate_pos Wn.rate_pos hp_jets hn_jets⟩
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
    obtain ⟨pp, qp, hpp, hqp, Wp, hδp⟩ := outgoing input' false
    obtain ⟨pn, qn, hpn, hqn, Wn, hδn⟩ := incoming output' true
    have hp_jets : ContinuationEndJetsAt u false input.val Wp.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_out) hUpLag false (s₀ := 1)
        (K.family.exact_positive c)
        (fun r hr ↦ by simpa only [Bool.false_eq_true, ite_false] using
          K.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u input' rfl hpp hqp Wp
    have hn_jets : ContinuationEndJetsAt u true output.val Wn.rate :=
      exists_zeroHContinuation_endJets_of_witness hA hZero rfl rfl
        (lowerBrane_isLagrangian G φ edge P₀ hprof_in) hUpLag true (s₀ := 0)
        (K.family.exact_negative c)
        (fun r hr ↦ by simpa only [Bool.false_eq_true, ite_false] using
          K.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩))
        (fun _ _ ↦ rfl) u output' rfl hpn hqn Wn
    exact ⟨Wp.rate, Wn.rate, Wp.rate_pos, Wn.rate_pos, hδp, hδn, hp_jets, hn_jets,
      continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
        Wp.rate_pos Wn.rate_pos hp_jets hn_jets⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
