module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsBlowup
import all JainFirst.Unconditional.ContinuationBubbles.RescalingNormalization
import all JainFirst.StripCompactnessRescaling

/-! Choose exact local graph Hofer scales after the native selected
gradient diverges. The smooth graph readback is only needed eventually
on the original fixed window; no global autonomous graph equation is used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Once the native gradient of the selected physical sequence diverges,
normalization can be carried out in its literal embedded graph. On a
signed end the readback and compact graph confinement need only hold
eventually in the fixed source window guaranteed by its exact collar. -/
theorem exists_normalized_selected_window_graph_scales
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    {i : M → V} {τ : ℕ → ℕ} (hτ : StrictMono τ) {x : ℕ → R2} (hx : ∀ n, x n ∈ openStrip)
    {q : R2} (hlim : Tendsto x atTop (𝓝 q))
    (hblow : Tendsto (fun n ↦ selectedBubbleWindowGradient i u (σ ∘ τ) (a ∘ τ) n (x n)) atTop atTop)
    {g : ℕ → ℂ → W} (hg : ∀ n, ContDiffOn ℝ ∞ (g n) complexStrip)
    {F : W → V} (hF : ContDiff ℝ 1 F) {Kg : Set W} (hKg : IsCompact Kg)
    (hRead : ∀ᶠ n in atTop, EqOn (F ∘ g n)
      ((i ∘ selectedBubbleWindowMap u σ a n) ∘ L) (complexStrip ∩ L ⁻¹' ball q 1))
    (hConf : ∀ᶠ n in atTop, MapsTo (g n) (complexStrip ∩ L ⁻¹' ball q 1) Kg) :
    ∃ (ρ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      ρ = τ ∧ StrictMono ρ ∧ (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm q)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (g (ρ n)) complexStrip (c n)‖ = 1 ∧
        ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (g (ρ n)) complexStrip y‖ ≤ 2 := by
  let z (n : ℕ) : ℂ := Complex.equivRealProdCLM.symm (x n)
  have hz (n : ℕ) : z n ∈ complexStrip := by
    change (L (Complex.equivRealProdCLM.symm (x n))).2 ∈ Icc (0 : ℝ) 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Ioo_subset_Icc_self (hx n)
  have hzlim : Tendsto z atTop (𝓝 (Complex.equivRealProdCLM.symm q)) :=
    (Complex.equivRealProdCLM.symm.continuous.tendsto q).comp hlim
  have hqS := isClosed_complexStrip.mem_of_tendsto hzlim (Eventually.of_forall hz)
  obtain ⟨C,hC,hDer⟩ := exists_uniform_embedding_readback_derivative hF hKg (V := ℂ)
  let B := C * ‖(Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hle : ∀ᶠ n in atTop, selectedBubbleWindowGradient i u (σ ∘ τ) (a ∘ τ) n (x n) ≤
      B * ‖fderivWithin ℝ (g (τ n)) complexStrip (z n)‖ := by
    filter_upwards [hlim.eventually (ball_mem_nhds _ one_pos),
      hτ.tendsto_atTop.eventually hRead,hτ.tendsto_atTop.eventually hConf] with n hn hnRead hnConf
    have he : L (z n) = x n := Complex.equivRealProdCLM.apply_symm_apply _
    have hQ : z n ∈ L ⁻¹' ball q 1 := by simpa only [mem_preimage,he] using mem_ball.2 hn
    have hO : IsOpen {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage Complex.continuous_im
    have hzO : z n ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := by
      change (L (z n)).2 ∈ Ioo (0 : ℝ) 1
      rw [he]
      exact hx n
    let f := i ∘ selectedBubbleWindowMap u σ a (τ n)
    have hEq : F ∘ g (τ n) =ᶠ[𝓝 (z n)] f ∘ L := by
      filter_upwards [hO.mem_nhds hzO,(isOpen_ball.preimage (L).continuous).mem_nhds hQ] with w hw hW
      exact hnRead ⟨Ioo_subset_Icc_self hw,hW⟩
    have h₁ := native_derivative_le_of_complex_readback (f := f) (g := f ∘ L)
      (fun _ _ ↦ rfl) (hz n)
    rw [he, ← hEq.fderivWithin_eq_of_nhds] at h₁
    have hdiff := Extraction.uniqueDiffOn_complexStrip _ (hz n)
    have h₂ := hDer (g (τ n)) complexStrip (z n) (hnConf ⟨hz n,hQ⟩) hdiff
      ((hg (τ n)).differentiableOn (by simp) _ (hz n))
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans ?_)
    dsimp [B]
    nlinarith [norm_nonneg (fderivWithin ℝ (g (τ n)) complexStrip (z n))]
  have hgb : Tendsto (fun n ↦ ‖fderivWithin ℝ (g (τ n)) complexStrip (z n)‖) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro t
    filter_upwards [hle,hblow.eventually_ge_atTop (B*t)] with n hn hbn
    exact le_of_mul_le_mul_left (hbn.trans hn) hB
  have hc (n : ℕ) :
      ContinuousOn (fun y ↦ ‖fderivWithin ℝ (g (τ n)) complexStrip y‖) complexStrip :=
    ((hg (τ n)).continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm
  obtain ⟨c,ε,R,hcS,hε,hcl,hεl,hR,hshrink,hscale⟩ := exists_normalized_strip_scales
    hc (fun _ _ _ ↦ norm_nonneg _) hz hqS hzlim hgb
  exact ⟨τ,c,ε,R,rfl,hτ,hcS,hε,hcl,hεl,hR,hshrink,hscale⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_normalized_selected_window_graph_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_normalized_selected_window_graph_scales

