module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AllResidualWindows
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.BoundedCentralLevel

/-! Assemble the zero-shift native central level and ordered escaping
profiles on one subsequence. The only analytic realization premise is
that every persistent original escaping window produces a charged
profile for the exact retained endpoint. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

def OrderedCentralLevelOn
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (δ B : ℝ) (Z : Finset ℂ) (v : R2 → M) : Prop :=
  let V : Set R2 := (physicalPunctures Z : Set R2)ᶜ
  let S := closedStrip ∩ V
  (↑Z : Set ℂ) ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ B ∧
  (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
    δ ≤ ∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) ∧
  (∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
    (∫ q in relativeContinuationDisk z r, continuationDensity D (u (σ n)).map q) < δ) ∧
  TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map) v atTop S ∧
  ContMDiffOn IR I ∞ v S ∧
  (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
    (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v z).toLinearMap) ∧
  (∀ z ∈ S, z.2 = 0 → v z ∈ lower (stripParameter z.1)) ∧
  (∀ z ∈ S, z.2 = 1 → v z ∈ upper (stripParameter z.1)) ∧
  ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u (σ n)).map) closedStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
    (S ∩ v ⁻¹' (extChartAt I p).source)

/-- One subsequence carries the actual central level and every realized
escaping level, and the same family controls residual mass in all compact
windows. There is no separate extraction for the central limit or a tolerance. -/
theorem ordered_continuation_core
    (u : ℕ → ContinuationStrip D lower upper input output)
    {χ δ B : ℝ} (hχ : 0 < χ) (hB : ∀ n, (u n).energy ≤ B)
    (hCentral : ∀ (σ : ℕ → ℕ), StrictMono σ →
      BoundedCentralContinuationLevel (u ∘ σ) δ B)
    (hStable : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hCharge : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ, P σ s →
      ∃ (Q : Set R2) (R : ℝ), MeasurableSet Q ∧ Q ⊆ closedStrip ∧
        (∀ q ∈ Q, |q.1| ≤ R) ∧ ∀ᶠ n in atTop,
          χ ≤ continuationNativeWindowMass u Q (σ n) (s n))
    (hRealize : RealizeAnyNativeWindow u P) :
    ∃ (N : ℕ) (F : ContinuationCentreFamily P N) (S : OrderedCentreRefinement F)
      (Z : Finset ℂ) (v : R2 → M),
      (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δ B Z v ∧
      (∀ i, i ≠ S.zeroIndex → P S.subsequence (S.centre i)) ∧
      ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
        ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n)) atTop (𝓝 0) := by
  let W := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : IsCompact W := isCompact_Icc.prod isCompact_Icc
  have hW : W ⊆ closedStrip := fun _ h ↦ h.2
  obtain ⟨N,F,hN,hMax,-,-⟩ :=
    exists_native_maximal_centres_with_residual_mass_tendsto_zero u W hc.measurableSet hW
      hχ (Eventually.of_forall hB) hStable hCharge (hRealize W hc hW)
  obtain ⟨S⟩ := exists_ordered_centre_refinement F
  obtain ⟨τ,Z,v,hτ,hCentral⟩ := hCentral S.subsequence S.strict_subsequence
  let S' := S.further τ hτ
  have hr := maximal_family_residual_all_native_windows u F hMax hStable hRealize
  refine ⟨N,F,S',Z,v,hN,?_,fun i hi ↦ S'.movable_realization hStable hi,?_⟩
  · exact hCentral
  · intro Q hQ hQS s hsep
    exact ordered_refinement_residual_native u S' hQ.measurableSet hQS (hr Q hQ hQS) hsep

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_continuation_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_continuation_core
