module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingConcentration
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AmbientGraphReadback
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling
import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
import JainFirst.Unconditional.Extraction.LevelChartConvergence

/-! Hofer normalization is chosen from genuine native concentration. Smooth
readback through the original graph gauge preserves blow-up on the fixed
compact confinement, before there is any rescaling or limiting map. -/

@[expose] public noncomputable section

open Function Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

omit [FiniteDimensional ℝ V] in
private theorem native_derivative_le_of_complex_readback
    {f : R2 → V} {g : ℂ → V} (heq : EqOn g (f ∘ L) complexStrip)
    {z : ℂ} (hz : z ∈ complexStrip) :
    ‖fderivWithin ℝ f closedStrip (L z)‖ ≤
      ‖fderivWithin ℝ g complexStrip z‖ * ‖(Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)‖ := by
  have hpre : Complex.equivRealProdCLM.symm ⁻¹' complexStrip = closedStrip := by
    ext q
    change (L (Complex.equivRealProdCLM.symm q)).2 ∈ Icc (0 : ℝ) 1 ↔ q.2 ∈ Icc (0 : ℝ) 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hrec : EqOn (g ∘ Complex.equivRealProdCLM.symm) f closedStrip := by
    intro q hq
    have hq' : Complex.equivRealProdCLM.symm q ∈ complexStrip := by
      change q ∈ Complex.equivRealProdCLM.symm ⁻¹' complexStrip
      rwa [hpre]
    simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using heq hq'
  have hu := uniqueDiffOn_closedStrip _ (show L z ∈ closedStrip from hz)
  have h := Complex.equivRealProdCLM.symm.comp_right_fderivWithin (f := g) (s := complexStrip) (x := L z)
    (by rwa [hpre])
  rw [hpre, ContinuousLinearEquiv.symm_apply_apply,
    fderivWithin_congr hrec (hrec (show L z ∈ closedStrip from hz))] at h
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- The actual positive concentration first gives original blow-up points,
then actual Hofer centres and scales for the literal embedded graph whose
smooth readback is the original physical strip. The small support radius
goes to zero while its normalized radius goes to infinity. -/
theorem exists_normalized_continuation_graph_scales
    (hf : form.IsNondegenerate) {i : M → V} (hi : IsEmbedding i)
    (hi' : IsImmersion I 𝓘(ℝ,V) ∞ i)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {g : ℕ → ℂ → W} (hg : ∀ n, ContDiffOn ℝ ∞ (g n) complexStrip)
    {F : W → V} (hF : ContDiff ℝ 1 F)
    (hRead : ∀ n, EqOn (F ∘ g n) (i ∘ stripMap (u n).map ∘ L) complexStrip)
    {z₀ : ℂ} {Kg : Set W} (hKg : IsCompact Kg)
    (hgK : ∀ n, MapsTo (g n) (complexStrip ∩ L ⁻¹' ball (L z₀) 1) Kg)
    {δ : ℝ} (hδ : 0 < δ)
    (hMass : ∀ r > 0, ∀ᶠ n in atTop, δ ≤
      ∫ z in ball (L z₀) r ∩ openStrip, continuationDensity D (u n).map z) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono σ ∧ (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (g (σ n)) complexStrip (c n)‖ = 1 ∧
        ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (g (σ n)) complexStrip y‖ ≤ 2 := by
  obtain ⟨σ,q,hσ,hq,hqlim,hblow⟩ :=
    exists_confined_continuation_blowup_centers_of_concentrated_mass hf hi hi' u hK hConf hδ hMass
  let z (n : ℕ) : ℂ := Complex.equivRealProdCLM.symm (q n)
  have hz (n : ℕ) : z n ∈ complexStrip := by
    change (L (Complex.equivRealProdCLM.symm (q n))).2 ∈ Icc (0 : ℝ) 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Ioo_subset_Icc_self (hq n)
  have hzlim : Tendsto z atTop (𝓝 z₀) := by
    change Tendsto (Complex.equivRealProdCLM.symm ∘ q) atTop (𝓝 z₀)
    simpa only [z,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
      (Complex.equivRealProdCLM.symm.continuous.tendsto (L z₀)).comp hqlim
  have hz₀ : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hzlim (Eventually.of_forall hz)
  obtain ⟨C,hC,hDer⟩ := exists_uniform_embedding_readback_derivative hF hKg (V := ℂ)
  let B := C * ‖(Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)‖ + 1
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hle : ∀ᶠ n in atTop,
      ‖fderivWithin ℝ (i ∘ stripMap (u (σ n)).map) closedStrip (q n)‖ ≤
        B * ‖fderivWithin ℝ (g (σ n)) complexStrip (z n)‖ := by
    filter_upwards [hqlim.eventually (ball_mem_nhds _ one_pos)] with n hn
    have he : L (z n) = q n := Complex.equivRealProdCLM.apply_symm_apply _
    have hKg' := hgK (σ n) (show z n ∈ complexStrip ∩ L ⁻¹' ball (L z₀) 1
      from ⟨hz n,show L (z n) ∈ ball (L z₀) 1 by rw [he]; exact hn⟩)
    have hdiff := Extraction.uniqueDiffOn_complexStrip _ (hz n)
    have hRead' : EqOn (F ∘ g (σ n)) ((i ∘ stripMap (u (σ n)).map) ∘ L) complexStrip := by
      simpa only [Function.comp_assoc] using hRead (σ n)
    have h₁ := native_derivative_le_of_complex_readback hRead' (hz n)
    rw [he] at h₁
    have h₂ := hDer (g (σ n)) complexStrip (z n) hKg' hdiff
      ((hg (σ n)).differentiableOn (by simp) _ (hz n))
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans ?_)
    dsimp only [B]
    nlinarith [norm_nonneg (fderivWithin ℝ (g (σ n)) complexStrip (z n))]
  have hgb : Tendsto (fun n ↦ ‖fderivWithin ℝ (g (σ n)) complexStrip (z n)‖)
      atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [hle, hblow.eventually_ge_atTop (B*a)] with n hn hbn
    exact (le_of_mul_le_mul_left (hbn.trans hn) hB)
  have hc (n : ℕ) : ContinuousOn (fun y ↦ ‖fderivWithin ℝ (g (σ n)) complexStrip y‖)
      complexStrip :=
    ((hg (σ n)).continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm
  obtain ⟨c,ε,R,hcS,hε,hcl,hεl,hR,hshrink,hscale⟩ := exists_normalized_strip_scales
    hc (fun _ _ _ ↦ norm_nonneg _) hz hz₀ hzlim hgb
  exact ⟨σ,c,ε,R,hσ,hcS,hε,hcl,hεl,hR,hshrink,hscale⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_normalized_continuation_graph_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_normalized_continuation_graph_scales
