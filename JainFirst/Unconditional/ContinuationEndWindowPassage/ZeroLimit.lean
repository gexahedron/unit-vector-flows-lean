module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.GradientReadout
public import JainFirst.Unconditional.ContinuationEndWindowPassage.Readout
public import JainFirst.Unconditional.ContinuationEndWindowPassage.HomogeneousUpgrade
public import JainFirst.Unconditional.ContinuationEndWindowPassage.LimitEquation
import all JainFirst.StripCompactnessRescaling

/-! Smooth limits of escaping exact zero-H endpoints, in the original
noncompact cylindrical ambient and with the literal selected side labels. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer StripCompactness

set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {P : StripData form}
  {hform : form.IsNondegenerate} {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
def realUnpunctured (Z : Finset R2) : Set R2 := closedStrip \ (Z : Set R2)
def complexUnpunctured (Z : Finset R2) : Set ℂ := complexStrip ∩ (L ⁻¹' (Z : Set R2)ᶜ)
def interiorUnpunctured (Z : Finset R2) : Set ℂ :=
  {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ (L ⁻¹' (Z : Set R2)ᶜ)
local notation "Sr" => realUnpunctured
local notation "Sc" => complexUnpunctured
local notation "Si" => interiorUnpunctured

/-- On a zero-Hamiltonian exact endpoint, the compact-value subsequence itself
converges smoothly away from the given finite set, including both edges. -/
theorem zeroH_escaping_end_limit {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    {K : Set M} (hK : IsCompact K)
    {δ C : ℝ} (hEstimate : LocalGradientEstimate P e (range j₀) (range j₁) K δ C)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (A : ℕ → Set ℝ)
    (hExact : ∀ n, (D n).ExactOnStripData P (A n))
    (hL₀ : ∀ n s, s ∈ A n → lower n (stripParameter s) = range j₀)
    (hL₁ : ∀ n s, s ∈ A n → upper n (stripParameter s) = range j₁)
    (hConf : ∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K)
    (Z : Finset R2)
    (hEn : ∀ z ∈ Sr Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∀ q ∈ relativeBall z r, q.1 + a n ∈ A n) ∧
      (∫ q in relativeBall z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ / 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      ContMDiffOn Iℂ I ∞ v (Sc Z) ∧ MapsTo v (Sc Z) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) v atTop (Sc Z) ∧
      (∀ z ∈ Sc Z, z.im = 0 → v z ∈ range j₀) ∧
      (∀ z ∈ Sc Z, z.im = 1 → v z ∈ range j₁) ∧
      (∀ z ∈ Si Z, mfderiv Iℂ I v z Complex.I =
        (P.complexStructure.freezeSmooth z.im) (v z) (mfderiv Iℂ I v z (1 : ℂ))) ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ shiftedComplexMap (u (σ n)) (a (σ n))) complexStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
        (Sc Z ∩ v ⁻¹' (extChartAt I p).source) := by
  let V : Set ℂ := L ⁻¹' (Z : Set R2)ᶜ
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl.preimage Complex.equivRealProdCLM.continuous
  have hMap : MapsTo (fun z : ℂ ↦ L z) (Sc Z) (Sr Z) := fun z hz ↦ ⟨hz.1,hz.2⟩
  obtain ⟨σ, v₀, hσ, hv₀, hK₀, hconv₀, hb₀, hb₁⟩ :=
    shifted_compact_values_and_traces he (he'.contMDiff.of_le (by simp))
      hK hclosed₀ hclosed₁ hEstimate hδ hC u a A hExact hL₀ hL₁ hConf Z hEn
  let v : ℂ → M := v₀ ∘ L
  let w : ℕ → ℂ → M := fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))
  have hu (n : ℕ) : ContMDiffOn Iℂ I ∞ (w n) complexStrip :=
    shiftedComplexMap_smooth (u (σ n)) (a (σ n))
  have hv : ContinuousOn v (Sc Z) := hv₀.comp Complex.equivRealProdCLM.continuous.continuousOn hMap
  have hval : TendstoLocallyUniformlyOn w v atTop (Sc Z) :=
    hconv₀.comp L hMap Complex.equivRealProdCLM.continuous.continuousOn
  have hLocal : LocalEndpointEquations P w (range j₀) (range j₁) V := by
    intro z hz
    obtain ⟨r, hr, hE⟩ := hEn (L z) (hMap hz)
    let Q := V ∩ L ⁻¹' ball (L z) r
    refine ⟨Q, hV.inter (isOpen_ball.preimage Complex.equivRealProdCLM.continuous),
      ⟨hz.2, mem_ball_self hr⟩, inter_subset_left, ?_⟩
    filter_upwards [hσ.tendsto_atTop.eventually hE] with n hn
    have hwindow (q : ℂ) (hq : q ∈ complexStrip ∩ Q) : q.re + a (σ n) ∈ A (σ n) :=
      hn.1 (L q) ⟨hq.2.2, hq.1⟩
    refine ⟨fun q hq ↦ shiftedComplexMap_zeroH_equation (u (σ n)) (hExact (σ n))
      (a (σ n)) hH hq.1 (hwindow q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩),
      fun q hq hq0 ↦ shiftedComplexMap_at_lower (u (σ n)) (hL₀ (σ n)) (a (σ n)) hq0 (hwindow q hq),
      fun q hq hq1 ↦ shiftedComplexMap_at_upper (u (σ n)) (hL₁ (σ n)) (a (σ n)) hq1 (hwindow q hq)⟩
  have hGrad (Q : Set ℂ) (hQ : IsCompact Q) (hQS : Q ⊆ Sc Z) : ∃ B, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖ ≤ B := by
    obtain ⟨B, hB⟩ := shifted_gradient_bound_on_compacts (he'.contMDiff.of_le (by simp))
      hEstimate hδ hC u a A hExact hL₀ hL₁ hConf sdiff_subset hEn
      (L '' Q) (hQ.image Complex.equivRealProdCLM.continuous) (fun _ ⟨z, hz, hzEq⟩ ↦ hzEq ▸ hMap (hQS hz))
    exact ⟨B, fun n z hz ↦ (shiftedComplexMap_gradient_le e (u (σ n)) (a (σ n)) (hQS hz).1).trans
      (hB (σ n) (L z) (mem_image_of_mem _ hz))⟩
  obtain ⟨hs, hjets⟩ :=
    homogeneous_window_smooth_and_jets he he' hj₀ hj₁ hclosed₀ hclosed₁ hV hu hLocal hv hval hGrad
  have hCR := homogeneous_equation_of_window_jets hV hu hs hval (fun p ↦ hjets p 1)
    (D := P) (by
      intro z hz
      obtain ⟨Q, hQ, hzQ, hQV, hEQ⟩ := hLocal z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
      exact hEQ.mono fun n hn ↦ hn.1 z ⟨hz.1, hzQ⟩)
  exact ⟨σ, v, hσ, hs, fun z hz ↦ hK₀ (hMap hz), hval,
    fun z hz hz0 ↦ hb₀ (L z) (hMap hz) hz0, fun z hz hz1 ↦ hb₁ (L z) (hMap hz) hz1, hCR, hjets⟩

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.zeroH_escaping_end_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.zeroH_escaping_end_limit
