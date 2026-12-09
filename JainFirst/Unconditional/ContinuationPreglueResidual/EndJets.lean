module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Unconditional.ContinuationChordEnds.Families

/-!
# Matched end jets at the original retained weight

The two pieces of a continuation breaking have opposite ends at the same
complete Hamiltonian chord.  An endpoint rate supplier applies both to the
continuation piece and to the ordinary piece, viewed by `Strip.toContinuation`.
Taking the minimum of their two rates leaves a rate strictly larger than the
original weight.  No map, chord, datum or weight is replaced.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Full end jets at every exact collar of one fixed endpoint datum and
fixed boundary pair.  This includes autonomous endpoint strips and allows
arbitrary data away from the specified collar. -/
def EndpointRateSupplier (P : StripData form) (L₀ L₁ : Set M) (δ : ℝ) : Prop :=
  ∀ {K : ContinuationData form} (out : Bool) {s₀ : ℝ},
    K.ExactOnStripData P (cobordismFixedBoundary_endRay out s₀) →
    ∀ {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)},
      (∀ s ∈ cobordismFixedBoundary_endRay out s₀,
        lower (stripParameter s) = L₀) →
      (∀ s ∈ cobordismFixedBoundary_endRay out s₀,
        upper (stripParameter s) = L₁) →
      ∀ (u : ContinuationStrip K lower upper input output)
        (g : HamiltonianChord P L₀ L₁),
        (if out then output else input) = g.val →
        ∃ rate : ℝ, 0 < rate ∧ δ < rate ∧ ContinuationEndJetsAt u out g.val rate

/-- End jets retain all their conclusions when the decay rate is decreased. -/
theorem endJetsAt_mono_rate {K : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output g : C(ChordInterval, M)}
    {u : ContinuationStrip K lower upper input output} {out : Bool} {rate κ : ℝ}
    (h : ContinuationEndJetsAt u out g rate) (hκ : κ ≤ rate) :
    ContinuationEndJetsAt u out g κ := by
  have hexp (s : ℝ) : Real.exp (-rate * |s|) ≤ Real.exp (-κ * |s|) :=
    Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hκ (abs_nonneg s)])
  constructor
  · intro V _ _ _ ι hι k
    obtain ⟨C, R, hC, hR, hbound⟩ := h.1 ι hι k
    exact ⟨C, R, hC, hR, fun s t ht hs ↦
      (hbound s t ht hs).trans (mul_le_mul_of_nonneg_left (hexp s) hC)⟩
  · intro x₀ Kc hKc hKW hgK k
    obtain ⟨C, R, hC, hR, hbound⟩ := h.2 x₀ Kc hKc hKW hgK k
    refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
    obtain ⟨hmem, hb⟩ := hbound s t ht hs
    exact ⟨hmem, hb.trans (mul_le_mul_of_nonneg_left (hexp s) hC)⟩

/-- The opposite matched ends of a negative breaking admit one rate
strictly above the retained weight. -/
theorem negative_matchedEndJets [I.Boundaryless] {K : ContinuationData form}
    {lower upper : ChordInterval → Set M} {P : StripData form} {L₀ L₁ : Set M}
    {δ : ℝ} (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁)
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) :
    ∃ κ : ℝ, 0 < κ ∧ δ < κ ∧
      ContinuationEndJetsAt w true x.val κ ∧
      ContinuationEndJetsAt u.toContinuation false x.val κ := by
  obtain ⟨κw, hκw, hδw, hw⟩ := hRate true (s₀ := 0) hcol.coefficients
    (fun s hs ↦ hcol.lower_eq _ (Or.inr ⟨s, hs, rfl⟩))
    (fun s hs ↦ hcol.upper_eq _ (Or.inr ⟨s, hs, rfl⟩)) w x rfl
  obtain ⟨κu, hκu, hδu, hu⟩ := hRate false (s₀ := 0)
    (ContinuationChordEnds.ofStripData_exactOnStripData P _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u.toContinuation x rfl
  exact ⟨min κw κu, lt_min hκw hκu, lt_min hδw hδu,
    endJetsAt_mono_rate hw (min_le_left _ _),
    endJetsAt_mono_rate hu (min_le_right _ _)⟩

/-- The opposite matched ends of a positive breaking admit one rate
strictly above the same retained weight. -/
theorem positive_matchedEndJets [I.Boundaryless] {K : ContinuationData form}
    {lower upper : ChordInterval → Set M} {P : StripData form} {L₀ L₁ : Set M}
    {δ : ℝ} (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁)
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) :
    ∃ κ : ℝ, 0 < κ ∧ δ < κ ∧
      ContinuationEndJetsAt w false x.val κ ∧
      ContinuationEndJetsAt u.toContinuation true x.val κ := by
  obtain ⟨κw, hκw, hδw, hw⟩ := hRate false (s₀ := 1) hcol.coefficients
    (fun s hs ↦ hcol.lower_eq _ (Or.inr ⟨s, hs, rfl⟩))
    (fun s hs ↦ hcol.upper_eq _ (Or.inr ⟨s, hs, rfl⟩)) w x rfl
  obtain ⟨κu, hκu, hδu, hu⟩ := hRate true (s₀ := 0)
    (ContinuationChordEnds.ofStripData_exactOnStripData P _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u.toContinuation x rfl
  exact ⟨min κw κu, lt_min hκw hκu, lt_min hδw hδu,
    endJetsAt_mono_rate hw (min_le_left _ _),
    endJetsAt_mono_rate hu (min_le_right _ _)⟩

/-- A pair of endpoint suppliers for the original negative and positive
boundary pairs of a continuation problem. -/
def BreakingRateSuppliers (Pm Pp : StripData form)
    (L₀m L₁m L₀p L₁p : Set M) (δ : ℝ) : Prop :=
  EndpointRateSupplier Pm L₀m L₁m δ ∧ EndpointRateSupplier Pp L₀p L₁p δ

end JainFirst.Unconditional.ContinuationPreglueResidual
