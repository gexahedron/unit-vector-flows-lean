module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingCases
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNormalization

/-! The actual centred selected-window derivative blow-up normalizes its
literal graph and selects an actual graph rescaling limit. Every output
row retains the original chosen shifts and selected indices. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {E' H' X V : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [MetricSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I' X} {D : ContinuationData form}
  {lower upper : ChordInterval → Set X} {input output : C(ChordInterval, X)}

private theorem complexBall_subset_real_preimage (q : R2) :
    ball (LInv q) 1 ⊆ L ⁻¹' ball q 1 := by
  intro z hz
  have hC : ‖L (z - LInv q)‖ ≤ ‖z - LInv q‖ := by
    change ‖((z - LInv q).re,(z - LInv q).im)‖ ≤ ‖z - LInv q‖
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨Complex.abs_re_le_norm (z - LInv q),Complex.abs_im_le_norm (z - LInv q)⟩
  rw [map_sub,ContinuousLinearEquiv.apply_symm_apply] at hC
  exact mem_ball.2 (by
    rw [dist_eq_norm]
    exact hC.trans_lt (by simpa only [dist_eq_norm] using (mem_ball.1 hz)))

/-- The selected physical derivative blow-up in the actual centred window
gives one genuine rescaled graph limit, with the original indices and
shifts. True local graph coefficients are sufficient; no fabricated global
autonomous strip is needed. -/
theorem exists_selected_window_graph_rescaling
    (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (a : ℕ → ℝ)
    {i : X → V} {τ : ℕ → ℕ} (hτ : StrictMono τ)
    {x : ℕ → R2} (hx : ∀ n, x n ∈ openStrip) {q : R2} (hlim : Tendsto x atTop (𝓝 q))
    (hblow : Tendsto (fun n ↦ selectedBubbleWindowGradient i u (σ ∘ τ) (a ∘ τ) n (x n)) atTop atTop)
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hΩ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hΩ.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed (range j₀)) (hC₁ : IsClosed (range j₁))
    (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
    (hTame : ∀ m ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ m v (J m v))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {w : ℕ → ℂ → M} (hw : ∀ n, ContMDiffOn Ic I ∞ (w n) complexStrip)
    {F : W → V} (hF : ContDiff ℝ 1 F)
    (hRead : ∀ᶠ n in atTop, EqOn (F ∘ (e ∘ w n))
      ((i ∘ selectedBubbleWindowMap u σ a n) ∘ L) (complexStrip ∩ L ⁻¹' ball q 1))
    (hLocal : ∀ᶠ n in atTop,
      (∀ z ∈ {r : ℂ | r.im ∈ Ioo (0 : ℝ) 1} ∩ L ⁻¹' ball q 1,
        mfderiv Ic I (w n) z Complex.I = J (w n z) (mfderiv Ic I (w n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1, z.im = 0 → w n z ∈ range j₀) ∧
      (∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1, z.im = 1 → w n z ∈ range j₁) ∧
      MapsTo (w n) (complexStrip ∩ L ⁻¹' ball q 1) K) :
    ∃ (κ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono κ ∧ StrictMono (σ ∘ τ ∘ κ) ∧
      (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 (LInv q)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (e ∘ w (τ (κ n))) complexStrip (c n)‖ = 1 ∧
        ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (e ∘ w (τ (κ n))) complexStrip y‖ ≤ 2) ∧
      ((Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧
        Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop ∧
        PlaneGraphRescalingLimit e J K (w ∘ τ ∘ κ) c ε) ∨
      ((LInv q).im = 0 ∧ ∃ b ≥ 0,
        Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 b) ∧
        HalfPlaneGraphRescalingLimit e J K (range j₀) false b (w ∘ τ ∘ κ) c ε) ∨
      ((LInv q).im = 1 ∧ ∃ b ≥ 0,
        Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop (𝓝 b) ∧
        HalfPlaneGraphRescalingLimit e J K (range j₁) true b (w ∘ τ ∘ κ) c ε)) := by
  let g (n : ℕ) := e ∘ w n
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hw n))
  have hConfG : ∀ᶠ n in atTop, MapsTo (g n) (complexStrip ∩ L ⁻¹' ball q 1) (e '' K) :=
    hLocal.mono fun n hn z hz ↦ mem_image_of_mem e (hn.2.2.2 hz)
  obtain ⟨ρ,c,ε,R,hρ,hρm,hcS,hε,hc,hε₀,hR,hShrink,hScale⟩ :=
    exists_normalized_selected_window_graph_scales u σ a hτ hx hlim hblow hg hF
      (hK.image he.continuous) hRead hConfG
  subst ρ
  have hLocal' : ∀ᶠ n in atTop,
      ContMDiffOn Ic I ∞ ((w ∘ τ) n) (complexStrip ∩ ball (LInv q) 1) ∧
      (∀ z ∈ {r : ℂ | r.im ∈ Ioo (0 : ℝ) 1} ∩ ball (LInv q) 1,
        mfderiv Ic I ((w ∘ τ) n) z Complex.I =
          J ((w ∘ τ) n z) (mfderiv Ic I ((w ∘ τ) n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball (LInv q) 1, z.im = 0 → (w ∘ τ) n z ∈ range j₀) ∧
      (∀ z ∈ complexStrip ∩ ball (LInv q) 1, z.im = 1 → (w ∘ τ) n z ∈ range j₁) ∧
      MapsTo ((w ∘ τ) n) (complexStrip ∩ ball (LInv q) 1) K := by
    filter_upwards [hρm.tendsto_atTop.eventually hLocal] with n hn
    have hsub := complexBall_subset_real_preimage q
    exact ⟨(hw (τ n)).mono inter_subset_left,
      fun z hz ↦ hn.1 z ⟨hz.1,hsub hz.2⟩,
      fun z hz ↦ hn.2.1 z ⟨hz.1,hsub hz.2⟩,
      fun z hz ↦ hn.2.2.1 z ⟨hz.1,hsub hz.2⟩,
      fun z hz ↦ hn.2.2.2 ⟨hz.1,hsub hz.2⟩⟩
  obtain ⟨κ,hκ,hCase⟩ := exists_rescaled_graph_case he he' hΩ hL₀ hL₁ hC₀ hC₁
    J U base hTame hK hKU hLocal' hcS hc hε hε₀ hR hShrink hScale
  exact ⟨κ,c ∘ κ,ε ∘ κ,R ∘ κ,hκ,hσ.comp (hτ.comp hκ),
    fun n ↦ hcS (κ n),fun n ↦ hε (κ n),
    hc.comp hκ.tendsto_atTop,hε₀.comp hκ.tendsto_atTop,hR.comp hκ.tendsto_atTop,
    hShrink.comp hκ.tendsto_atTop,hκ.tendsto_atTop.eventually hScale,hCase⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_selected_window_graph_rescaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_selected_window_graph_rescaling
