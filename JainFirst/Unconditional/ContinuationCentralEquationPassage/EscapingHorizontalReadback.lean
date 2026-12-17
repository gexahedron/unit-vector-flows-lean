module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLimitTailLipschitz
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence

/-! The exact autonomous profile inherits its physical horizontal bound
from original continuation small energy and the same sequence's window masses. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

theorem escaping_horizontal_bound_of_original_small_energy
    (hω : form.IsNondegenerate) {i : M → Y} (hi : Isometry i)
    (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in relativeBall z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in relativeBall z r, continuationDensity D (u n).map q))
    {L₀ L₁ K : Set M} {v : ℂ → M}
    (hLevel : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u n) (a n)) ∅ v)
    (hExact : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ᶠ n in atTop, ∀ z ∈ W,
      z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁)
    (hρ : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm)) closedStrip)
    (hρ₀ : 0 ≤ᵐ[volume.restrict closedStrip] continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm)) :
    ∃ (R B : ℝ), 0 ≤ B ∧ ∀ s a' : ℝ, R ≤ |s| → |a' - s| ≤ (1 : ℝ) / 16 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        dist ((v ∘ Complex.equivRealProdCLM.symm) (a', t))
          ((v ∘ Complex.equivRealProdCLM.symm) (s, t)) ≤ B * |a' - s| := by
  obtain ⟨_,hVals,_⟩ := native_escaping_real_readout u a hLevel
  have hRealVals : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z + (a n, 0)))
      (v ∘ Complex.equivRealProdCLM.symm) atTop closedStrip := by
    have hh : TendstoLocallyUniformlyOn
        (fun n ↦ stripMap (compactStripShift (a n) (u n).map))
        (v ∘ Complex.equivRealProdCLM.symm) atTop closedStrip := by
      simpa only [realUnpunctured,Finset.coe_empty,sdiff_empty] using hVals
    exact hh.congr fun n z _ ↦ by
      rw [stripMap_compactStripShift]
      congr
      simp only [add_zero]
  refine native_limit_horizontal_lipschitz_of_finite_energy hi hiSmooth hδ hC u a hEstimate
    hRealVals hρ hρ₀ ?_
  intro W hW hWS
  obtain ⟨hs,_,hval,_,_,_,hj⟩ := hLevel
  have hh := shifted_autonomous_complex_window_mass_tendsto hω u a
    (exactEndpointLocus_coefficients D P lower upper L₀ L₁) ∅ v
    hs hval hj hW (by simpa only [Finset.coe_empty,sdiff_empty] using hWS)
    ((hExact W hW hWS).mono fun n hn z hz ↦ hn z hz.1)
  exact hh

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.escaping_horizontal_bound_of_original_small_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.escaping_horizontal_bound_of_original_small_energy
