module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CommonLevelSubsequence

/-! Further subsequences preserve the exact autonomous end and physical
charge of an already retained escaping profile. No point of concentration,
limit map, endpoint, or charge window is chosen again. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {L₀ L₁ K : Set M}

local notation "R2" => (ℝ × ℝ)

/-- The fixed physical charge window, measured against the original data
and source measure, not a rescaled energy of a different representative. -/
structure NativeEscapingWindowCharge
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (χ : ℝ) (Q : Set R2) (R : ℝ) : Prop where
  measurable : MeasurableSet Q
  closed_strip : Q ⊆ closedStrip
  bounded_longitudinal : ∀ q ∈ Q, |q.1| ≤ R
  charge : ∀ᶠ n in atTop, χ ≤ continuationNativeWindowMass u Q (σ n) (a n)

/-- An actual retained profile on a chosen sequence. The escape sign and
exact endpoint are fixed; the point charges and the accounting charge
are in the unchanged physical coordinates of the continuation sequence. -/
structure NativeEscapingProfile (P : StripData form) (L₀ L₁ K : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (positive : Bool) (δ A χ : ℝ) (Z : Finset R2) (v : ℂ → M) (Q : Set R2) (R : ℝ) : Prop where
  strict_subsequence : StrictMono σ
  escape : Tendsto a atTop (if positive then atTop else atBot)
  exact_windows : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
    ∀ᶠ n in atTop, ∀ z ∈ W, z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁
  concentration_in_strip : (Z : Set R2) ⊆ closedStrip
  concentration_cost : (Z.card : ℝ) * δ ≤ A
  concentration_mass : ∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
    δ ≤ ∫ q in relativeBall z r, continuationDensity D (u (σ n)).map (q + (a n, 0))
  limit : NativeEscapingLimit P L₀ L₁ K
    (fun n ↦ shiftedComplexMap (u (σ n)) (a n)) Z v
  window_charge : NativeEscapingWindowCharge u σ a χ Q R

/-- Smoothness, confinement, the exact autonomous equation and both native
boundary labels are unchanged; each all-order canonical local jet and the
values converge along the prescribed refinement to the very same map. -/
theorem native_escaping_limit_refine {w : ℕ → ℂ → M} {Z : Finset R2} {v : ℂ → M}
    (h : NativeEscapingLimit P L₀ L₁ K w Z v) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeEscapingLimit P L₀ L₁ K (w ∘ τ) Z v := by
  obtain ⟨hs,hK,hv,h₀,h₁,hEq,hj⟩ := h
  exact ⟨hs,hK,level_window_convergence_subsequence hv hτ,h₀,h₁,hEq,
    fun p k ↦ level_window_convergence_subsequence (hj p k) hτ⟩

theorem NativeEscapingWindowCharge.refine
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {χ : ℝ} {Q : Set R2} {R : ℝ} (h : NativeEscapingWindowCharge u σ a χ Q R)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeEscapingWindowCharge u (σ ∘ τ) (a ∘ τ) χ Q R :=
  ⟨h.measurable,h.closed_strip,h.bounded_longitudinal,hτ.tendsto_atTop.eventually h.charge⟩

/-- The selected window and point charges, signed escape, and exact
autonomous limit all persist under the same supplied refinement. -/
theorem NativeEscapingProfile.refine
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {positive : Bool} {δ A χ : ℝ} {Z : Finset R2} {v : ℂ → M} {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ A χ Z v Q R)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeEscapingProfile P L₀ L₁ K u (σ ∘ τ) (a ∘ τ) positive δ A χ Z v Q R :=
  ⟨h.strict_subsequence.comp hτ,h.escape.comp hτ.tendsto_atTop,
    fun W hW hWS ↦ hτ.tendsto_atTop.eventually (h.exact_windows W hW hWS),
    h.concentration_in_strip,h.concentration_cost,
    fun z hz r hr ↦ hτ.tendsto_atTop.eventually (h.concentration_mass z hz r hr),
    native_escaping_limit_refine h.limit hτ,h.window_charge.refine hτ⟩

/-- Local eventual smallness for the original density outside the retained
punctures also survives the same refinement with the very same witnessing
radius at each source point. This does not rely on any reconstructed strip. -/
theorem native_escaping_smallness_refine
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {δ : ℝ} {Z : Finset R2}
    (h : ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeBall z r, continuationDensity D (u (σ n)).map (q + (a n, 0))) < δ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeBall z r, continuationDensity D
        (u ((σ ∘ τ) n)).map (q + ((a ∘ τ) n, 0))) < δ := by
  intro z hz
  obtain ⟨r,hr,hMass⟩ := h z hz
  exact ⟨r,hr,hτ.tendsto_atTop.eventually hMass⟩

/-- On exact endpoint windows this refined threshold is also valid for
the native autonomous density, without changing the source or threshold. -/
theorem NativeEscapingProfile.refined_autonomous_smallness
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {positive : Bool} {δ A χ : ℝ} {Z : Finset R2} {v : ℂ → M} {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ A χ Z v Q R)
    (hSmall : ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeBall z r, continuationDensity D (u (σ n)).map (q + (a n, 0))) < δ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeBall z r, stripDensity P
        (compactStripShift ((a ∘ τ) n) (u ((σ ∘ τ) n)).map) q) < δ :=
  shifted_endpoint_local_threshold (u ∘ σ ∘ τ) (a ∘ τ) Z (h.refine hτ).exact_windows
    (native_escaping_smallness_refine hSmall hτ)

/-- The concrete realization predicate for the maximal escaping family.
The fixed data indexed by the sign are the two actual autonomous ends of
the original continuation, rather than independently chosen endpoints. -/
def NativeChargedEscapingProfile (ends : Bool → StripData form) (L₀ L₁ K : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (δ A χ : ℝ)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ (positive : Bool) (Z : Finset R2) (v : ℂ → M) (Q : Set R2) (R : ℝ),
    NativeEscapingProfile (ends positive) (L₀ positive) (L₁ positive) (K positive)
      u σ a positive δ A χ Z v Q R

variable {ends : Bool → StripData form} {left right target : Bool → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ A χ : ℝ}

/-- The concrete stability premise of maximal-centre selection. The two
actual ends and the selected sign, punctures, limit and window are fixed. -/
theorem NativeChargedEscapingProfile.keep (σ τ : ℕ → ℕ) (_hσ : StrictMono σ)
    (hτ : StrictMono τ) (a : ℕ → ℝ)
    (h : NativeChargedEscapingProfile ends left right target u δ A χ σ a) :
    NativeChargedEscapingProfile ends left right target u δ A χ (σ ∘ τ) (a ∘ τ) := by
  obtain ⟨positive,Z,v,Q,R,h⟩ := h
  exact ⟨positive,Z,v,Q,R,h.refine hτ⟩

/-- The concrete physical cost premise of maximal-centre selection. The
window is the same one recorded in the existing realization. -/
theorem NativeChargedEscapingProfile.charge (σ : ℕ → ℕ) (_hσ : StrictMono σ) (a : ℕ → ℝ)
    (h : NativeChargedEscapingProfile ends left right target u δ A χ σ a) :
    ∃ (Q : Set R2) (R : ℝ), MeasurableSet Q ∧ Q ⊆ closedStrip ∧
      (∀ q ∈ Q, |q.1| ≤ R) ∧ ∀ᶠ n in atTop, χ ≤ continuationNativeWindowMass u Q (σ n) (a n) := by
  obtain ⟨_,_,_,Q,R,h⟩ := h
  exact ⟨Q,R,h.window_charge.measurable,h.window_charge.closed_strip,
    h.window_charge.bounded_longitudinal,h.window_charge.charge⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_limit_refine

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeEscapingProfile.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeEscapingProfile.refine

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_smallness_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_smallness_refine

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeEscapingProfile.refined_autonomous_smallness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeEscapingProfile.refined_autonomous_smallness

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeChargedEscapingProfile.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeChargedEscapingProfile.keep

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeChargedEscapingProfile.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeChargedEscapingProfile.charge
