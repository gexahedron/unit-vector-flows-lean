module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentreFamily

/-! A single maximal original continuation family controls every fixed
compact observation window, not only the window used to select the family. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

local notation "R2" => (ℝ × ℝ)

def RealizeAnyNativeWindow (u : ℕ → ContinuationStrip D lower upper input output)
    (P : (ℕ → ℕ) → (ℕ → ℝ) → Prop) : Prop :=
  ∀ (W : Set R2), IsCompact W → W ⊆ closedStrip →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ,
    Tendsto (fun n ↦ |s n|) atTop atTop → ∀ d > (0 : ℝ),
    ENNReal.ofReal d < limsup (fun n ↦ ENNReal.ofReal
      (continuationNativeWindowMass u W (σ n) (s n))) atTop →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ)

/-- Maximality, rather than a new subsequence for each observation
window, gives vanishing original energy in every escaping compact window. -/
theorem maximal_family_residual_all_native_windows
    (u : ℕ → ContinuationStrip D lower upper input output)
    {N : ℕ} (F : ContinuationCentreFamily P N)
    (hMax : ∀ N', Nonempty (ContinuationCentreFamily P N') → N' ≤ N)
    (hStable : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hRealize : RealizeAnyNativeWindow u P) :
    ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      F.ResidualVanishing (continuationNativeWindowMass u W) := by
  intro W hW hWS d hd
  by_contra! hBad
  have hFar (b : ℝ) : ∃ᶠ n in atTop, ∃ s : ℝ,
      (∀ i, b ≤ |s - F.centre i n|) ∧ d ≤ continuationNativeWindowMass u W (F.subsequence n) s := by
    exact (not_eventually.1 (hBad (max b 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))).mono fun n hn ↦ by
      push Not at hn
      obtain ⟨s,hgap,hmass⟩ := hn
      exact ⟨s,fun i ↦ (le_max_left _ _).trans (hgap i),hmass⟩
  obtain ⟨ν,s,hν,hsep,hmass⟩ :=
    choose_escaping_continuation_centre
      (fun n z ↦ continuationNativeWindowMass u W (F.subsequence n) z) F.centre hFar
  have hEscape : Tendsto (fun n ↦ |s n|) atTop atTop := by
    simpa only [F.central,sub_zero] using hsep 0
  have hlim : ENNReal.ofReal d ≤ limsup (fun n ↦ ENNReal.ofReal
      (continuationNativeWindowMass u W ((F.subsequence ∘ ν) n) (s n))) atTop :=
    le_limsup_of_frequently_le' ((Eventually.of_forall fun n ↦
      ENNReal.ofReal_le_ofReal (hmass n)).frequently)
  have hhalf : ENNReal.ofReal (d / 2) < ENNReal.ofReal d :=
    (ENNReal.ofReal_lt_ofReal_iff hd).2 (half_lt_self hd)
  obtain ⟨ρ,hρ,hs⟩ := hRealize W hW hWS (F.subsequence ∘ ν) (F.strictMono.comp hν)
    s hEscape (d / 2) (half_pos hd) (hhalf.trans_le hlim)
  have hGap (i : Fin (N + 1)) :
      Tendsto (fun n ↦ |(s ∘ ρ) n - F.centre i ((ν ∘ ρ) n)|) atTop atTop :=
    (hsep i).comp hρ.tendsto_atTop
  obtain ⟨G, -⟩ := F.exists_append (hν.comp hρ) hStable (s ∘ ρ) hGap hs
  exact (Nat.not_succ_le_self N) (hMax (N + 1) ⟨G⟩)

/-- The residual statement is unchanged by both the order permutation
and any further refinement, such as the central-limit extraction. -/
theorem ordered_refinement_residual_native
    (u : ℕ → ContinuationStrip D lower upper input output)
    {N : ℕ} {F : ContinuationCentreFamily P N} (S : OrderedCentreRefinement F)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip)
    (hResidual : F.ResidualVanishing (continuationNativeWindowMass u W))
    {s : ℕ → ℝ} (hEsc : ∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) :
    Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n)) atTop (𝓝 0) := by
  apply hResidual.tendsto_zero_along (continuationNativeWindowMass_nonneg u hW hWS)
    S.strict.tendsto_atTop
  intro i
  have h := hEsc (S.order.symm i)
  simpa only [OrderedCentreRefinement.centre,Function.comp_apply,Equiv.apply_symm_apply] using h

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.maximal_family_residual_all_native_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.maximal_family_residual_all_native_windows

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_refinement_residual_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_refinement_residual_native
