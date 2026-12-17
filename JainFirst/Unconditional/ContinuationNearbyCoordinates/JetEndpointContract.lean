module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
public import JainFirst.Unconditional.ContinuationChordEnds.Families

/-! End certificates of the same original endpoint data supply both the
continuation component and every translated autonomous component. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The native end-jet theorem for one original endpoint, with its exact
datum, boundary sets, complete chord and retained weight. -/
def EndpointEndJets (P : StripData form) (L₀ L₁ : Set M) (δ : ℝ) : Prop :=
  ∀ {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} (out : Bool) {s₀ : ℝ},
    K.ExactOnStripData P (cobordismFixedBoundary_endRay out s₀) →
    (∀ s ∈ cobordismFixedBoundary_endRay out s₀, lower (stripParameter s) = L₀) →
    (∀ s ∈ cobordismFixedBoundary_endRay out s₀, upper (stripParameter s) = L₁) →
    ∀ (u : ContinuationStrip K lower upper input output) (g : HamiltonianChord P L₀ L₁),
    (if out then output else input) = g.val →
    ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ContinuationEndJetsAt u out g.val rate

/-- Assemble full native continuation jets from the two original endpoint
certificates. Neither endpoint, weight nor continuation datum is changed. -/
theorem fullEndJets_of_endpointSuppliers [I.Boundaryless]
    {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set M} {δ : ℝ}
    (hm : EndpointEndJets Pm L₀m L₁m δ) (hp : EndpointEndJets Pp L₀p L₁p δ)
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {sm sp : ℝ}
    (hKm : K.ExactOnStripData Pm (cobordismFixedBoundary_endRay true sm))
    (hKp : K.ExactOnStripData Pp (cobordismFixedBoundary_endRay false sp))
    (hLm : ∀ s ∈ cobordismFixedBoundary_endRay true sm, lower (stripParameter s) = L₀m)
    (hUm : ∀ s ∈ cobordismFixedBoundary_endRay true sm, upper (stripParameter s) = L₁m)
    (hLp : ∀ s ∈ cobordismFixedBoundary_endRay false sp, lower (stripParameter s) = L₀p)
    (hUp : ∀ s ∈ cobordismFixedBoundary_endRay false sp, upper (stripParameter s) = L₁p)
    {input : HamiltonianChord Pp L₀p L₁p} {output : HamiltonianChord Pm L₀m L₁m}
    (u : ContinuationStrip K lower upper input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  obtain ⟨rp, hrp, hδp, hPos⟩ := hp false hKp hLp hUp u input rfl
  obtain ⟨rn, hrn, hδn, hNeg⟩ := hm true hKm hLm hUm u output rfl
  exact ⟨rp, rn, hrp, hrn, hδp, hδn, hPos, hNeg,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
      hrp hrn hPos hNeg⟩

/-- Apply exactly the same endpoint theorem to a genuine native autonomous
strip. In particular it applies unchanged after any longitudinal shift. -/
theorem autonomousEndJets_of_endpointSupplier [I.Boundaryless]
    {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}
    (h : EndpointEndJets P L₀ L₁ δ)
    {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)
    (out : Bool) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    ∃ rate > δ, AmbientTailJets (i ∘ stripMap u.map)
      (fun z : Point ↦ i ((if out then output else input).val (chordParameter z.2))) out rate := by
  have hg : (if out then output.val else input.val) = (if out then output else input).val := by
    cases out <;> rfl
  obtain ⟨rate, _, hδ, hJet⟩ := h out (s₀ := 0)
    (ofStripData_exactOnStripData P _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    u.toContinuation (if out then output else input) hg
  exact ⟨rate, hδ, ambientTailJets_of_continuationEndJetsAt u.toContinuation hJet i hi⟩

end JainFirst.Unconditional.ContinuationNearbyCoordinates
