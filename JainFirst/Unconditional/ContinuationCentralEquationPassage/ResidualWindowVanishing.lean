module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MaximalEscapingCentres

/-! A single maximal family controls all residual mass tolerances. An
arbitrary new sequence escaping every retained centre has window mass
tending to zero in the original sequence coordinates and density. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

variable {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

/-- The selected family's residual control also persists along any supplied
cofinal reindexing. All centres are reindexed together, with the original
source sequence still read through the selected map. -/
theorem ContinuationCentreFamily.ResidualVanishing.tendsto_zero_along
    {N : ℕ} {F : ContinuationCentreFamily P N} {mass : ℕ → ℝ → ℝ}
    (hResidual : F.ResidualVanishing mass) (hnonneg : ∀ n s, 0 ≤ mass n s)
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    {s : ℕ → ℝ} (hEsc : ∀ i, Tendsto (fun n ↦ |s n - F.centre i (τ n)|) atTop atTop) :
    Tendsto (fun n ↦ mass (F.subsequence (τ n)) (s n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨R,_,hNear⟩ := hResidual ε hε
  have hFar : ∀ᶠ n in atTop, ∀ i, R ≤ |s n - F.centre i (τ n)| :=
    eventually_all.2 fun i ↦ (hEsc i).eventually_ge_atTop R
  filter_upwards [hτ.eventually hNear,hFar] with n hn hfar
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (F.subsequence (τ n)) (s n))]
    using hn (s n) hfar

/-- Uniform residual smallness of one family gives genuine convergence to
zero along every escaping sequence, without changing its indexing. -/
theorem ContinuationCentreFamily.ResidualVanishing.tendsto_zero
    {N : ℕ} {F : ContinuationCentreFamily P N} {mass : ℕ → ℝ → ℝ}
    (hResidual : F.ResidualVanishing mass) (hnonneg : ∀ n s, 0 ≤ mass n s)
    {s : ℕ → ℝ} (hEsc : ∀ i, Tendsto (fun n ↦ |s n - F.centre i n|) atTop atTop) :
    Tendsto (fun n ↦ mass (F.subsequence n) (s n)) atTop (𝓝 0) :=
  hResidual.tendsto_zero_along hnonneg tendsto_id hEsc

section Native

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

/-- The residual readout uses an actual translated window on the original
source, with its original continuation density and source measure. -/
def continuationNativeWindowMass
    (u : ℕ → ContinuationStrip D lower upper input output) (W : Set R2)
    (n : ℕ) (s : ℝ) : ℝ :=
  ∫ q in shiftedContinuationWindow s W, continuationDensity D (u n).map q

theorem continuationNativeWindowMass_nonneg
    (u : ℕ → ContinuationStrip D lower upper input output)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) (n : ℕ) (s : ℝ) :
    0 ≤ continuationNativeWindowMass u W n s := by
  refine integral_nonneg_of_ae ((ae_restrict_iff' (shiftedContinuationWindow_measurable s hW)).2 ?_)
  filter_upwards [closedStrip_ae_le_openStrip
    (shiftedContinuationWindow_subset_closedStrip s hWS)] with q hq hqW
  exact (u n).density_nonneg (hq hqW)

/-- A positive native limsup may produce another realized escaping centre.
The same fixed positive charge applies to every such realization, however
small its admitted limsup lower bound. One maximal family then suffices for
every residual tolerance and every escaping sequence, without a new extraction
depending on that tolerance or sequence. -/
theorem exists_native_maximal_centres_with_residual_mass_tendsto_zero
    (u : ℕ → ContinuationStrip D lower upper input output)
    (W : Set R2) (hW : MeasurableSet W) (hWS : W ⊆ closedStrip)
    {χ B : ℝ} (hχ : 0 < χ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (hStable : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hCharge : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ, P σ s →
      ∃ (Q : Set R2) (R : ℝ), MeasurableSet Q ∧ Q ⊆ closedStrip ∧
        (∀ q ∈ Q, |q.1| ≤ R) ∧ ∀ᶠ n in atTop,
          χ ≤ continuationNativeWindowMass u Q (σ n) (s n))
    (hRealize : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ,
      Tendsto (fun n ↦ |s n|) atTop atTop → ∀ d > (0 : ℝ),
      ENNReal.ofReal d < limsup (fun n ↦ ENNReal.ofReal
        (continuationNativeWindowMass u W (σ n) (s n))) atTop →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ)) :
    ∃ (N : ℕ) (F : ContinuationCentreFamily P N), (N : ℝ) * χ ≤ B ∧
      (∀ N', Nonempty (ContinuationCentreFamily P N') → N' ≤ N) ∧
      F.ResidualVanishing (continuationNativeWindowMass u W) ∧
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - F.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (F.subsequence n) (s n)) atTop (𝓝 0) := by
  have hCost (N : ℕ) (hF : Nonempty (ContinuationCentreFamily P N)) : (N : ℝ) * χ ≤ B := by
    obtain ⟨F⟩ := hF
    exact F.cost_le_native_energy u hB hCharge
  have hPersistent (σ : ℕ → ℕ) (hσ : StrictMono σ) (s : ℕ → ℝ)
      (hs : Tendsto (fun n ↦ |s n|) atTop atTop) (d : ℝ) (hd : 0 < d)
      (hdens : ∀ᶠ n in atTop, d ≤ continuationNativeWindowMass u W (σ n) (s n)) :
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ) := by
    have hlim : ENNReal.ofReal d ≤ limsup (fun n ↦ ENNReal.ofReal
        (continuationNativeWindowMass u W (σ n) (s n))) atTop :=
      le_limsup_of_frequently_le' ((hdens.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn).frequently)
    have hhalf : ENNReal.ofReal (d / 2) < ENNReal.ofReal d :=
      (ENNReal.ofReal_lt_ofReal_iff hd).2 (half_lt_self hd)
    exact hRealize σ hσ s hs (d / 2) (half_pos hd) (hhalf.trans_le hlim)
  obtain ⟨N,F,hN,hMax,hResidual⟩ :=
    exists_maximal_continuation_centres_of_cost (continuationNativeWindowMass u W)
      hχ hCost hStable hPersistent
  exact ⟨N,F,hN,hMax,hResidual,fun _ hs ↦
    hResidual.tendsto_zero (continuationNativeWindowMass_nonneg u hW hWS) hs⟩

end Native

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ContinuationCentreFamily.ResidualVanishing.tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ContinuationCentreFamily.ResidualVanishing.tendsto_zero

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_native_maximal_centres_with_residual_mass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_native_maximal_centres_with_residual_mass_tendsto_zero
