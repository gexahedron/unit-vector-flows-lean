module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedGaugedBound
public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsNative
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation

/-! Native smaller-scale Hofer selection on the exact moving gauged graph, restricted to the specified comparable lens. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,R2)

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "IG" => ModelWithCorners.prod IR I

local notation "aff" => StableExtraction.planeRescale

/-- A moving positively charged small ball, written in the original
complex source (its energy is the original physical measure), supplies
true concentration at its finite lens limiting coordinate. -/
theorem selected_shifted_smaller_charge_concentrates_original
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) {b y : ℕ → ℂ} {d r : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hCharge : ∀ᶠ n in atTop, η ≤ ∫ z in ball (planeRescale (b n) (d n) (y n)) (d n*r n),
      selectedShiftedBubbleDensity u σ s n z) :
    ∀ t > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball q t,
      affineDensityPullback ((s n:ℂ)+b n) (d n) (continuationBubbleComplexDensity (u (σ n))) z := by
  intro t ht
  have hD : Tendsto (fun n ↦ dist (y n) q) atTop (𝓝 (dist q q)) := hy.dist tendsto_const_nhds
  rw [dist_self] at hD
  have hSmall : ∀ᶠ n in atTop, r n + dist (y n) q < t := by
    exact (by simpa only [zero_add] using hr.add hD :
      Tendsto (fun n ↦ r n + dist (y n) q) atTop (𝓝 0)).eventually (Iio_mem_nhds ht)
  filter_upwards [hSmall,hCharge] with n hn hC
  let V := ball q t
  let Q := StripCompactness.affineFootprint (b n) (d n) V
  let f := selectedShiftedBubbleDensity u σ s n
  have hSub : ball (planeRescale (b n) (d n) (y n)) (d n*r n) ⊆ Q := by
    intro z hz
    let w := (z - b n)/(d n : ℂ)
    have hW : planeRescale (b n) (d n) w = z := by
      change _ + d n • w = _
      rw [Complex.real_smul,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hd n).ne')]
      abel
    change z ∈ (fun w : ℂ ↦ b n + d n • w) '' V
    refine ⟨w,?_,hW⟩
    have hDist : dist (planeRescale (b n) (d n) w) (planeRescale (b n) (d n) (y n)) =
        d n * dist w (y n) := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖b n + d n • w - (b n + d n • y n)‖ = _
      rw [show b n + d n • w - (b n + d n • y n) = d n • (w-y n) by rw [smul_sub]; abel,
        norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)]
    have hWY : dist w (y n) < r n := by
      rw [← hW,mem_ball,hDist] at hz
      exact lt_of_mul_lt_mul_left hz (hd n).le
    exact mem_ball.2 ((dist_triangle w (y n) q).trans_lt (by linarith [hWY]))
  have hGe : (∫ z in ball (planeRescale (b n) (d n) (y n)) (d n*r n), f z) ≤ ∫ z in Q, f z :=
    setIntegral_mono_set (selected_shifted_bubble_density_control u σ s n).1.integrableOn
      (Eventually.of_forall (selected_shifted_bubble_density_control u σ s n).2.1) hSub.eventuallySubset
  refine (hC.trans hGe).trans_eq ?_
  rw [show (∫ z in Q,f z) = ∫ z in V, (d n)^2 * f (aff (b n) (d n) z) by
    simpa only [Q,V,StableExtraction.planeRescale,Complex.real_smul] using
      StripCompactness.integral_affineFootprint (K := V) isOpen_ball.measurableSet
        (b n) (hd n).ne' f]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z _
  change d n^2 * continuationBubbleComplexDensity (u (σ n)) (aff (b n) (d n) z+(s n:ℂ)) =
    d n^2 * continuationBubbleComplexDensity (u (σ n)) (aff ((s n:ℂ)+b n) (d n) z)
  congr 2
  dsimp [StableExtraction.planeRescale]
  abel

/-- Hofer-normalize a true concentration in the original comparable
lens, without escaping that lens or replacing the physical gauge.
The eventual normalization is on the exact graph used by both the
interior and signed edge elliptic limits. -/
theorem selected_gauged_smaller_lens_hofer_normalization
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (s : ℕ → ℝ) (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e : R2 × M → W} (he : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {q : R2} {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBound : ∀ᶠ n in atTop, ∀ z ∈ L ⁻¹' ball q 1,
      let grad := ‖fderivWithin ℝ (e ∘ selectedWindowGaugedComplexGraph G u σ s n) complexStrip z‖
      selectedShiftedBubbleDensity u σ s n z ≤ C * (grad * (grad+B)))
    (site : ℂ) {η : ℝ} (hη : 0 < η)
    (hMass : ∀ r > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball site r,
      affineDensityPullback ((s n:ℂ)+c n) (d n) (continuationBubbleComplexDensity (u (σ n))) z) :
    ∃ (τ : ℕ → ℕ) (b : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧ (∀ n, b n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto b atTop (𝓝 (LInv q)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (b n-c (τ n))/(d (τ n):ℂ)) atTop (𝓝 site) ∧
      Tendsto (fun n ↦ ε n/d (τ n)) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let w := e ∘ selectedWindowGaugedComplexGraph G u σ s (τ n)
        ε n * ‖fderivWithin ℝ w complexStrip (b n)‖ = 1 ∧
          ∀ z ∈ complexStrip, dist (b n) z ≤ ε n*R n →
            ε n * ‖fderivWithin ℝ w complexStrip z‖ ≤ 2 := by
  let w (n : ℕ) := e ∘ selectedWindowGaugedComplexGraph G u σ s n
  let g (n : ℕ) (z : ℂ) := w n (z-(s n:ℂ))
  have hw (n : ℕ) : ContDiffOn ℝ ∞ (w n) complexStrip :=
    (he.comp_contMDiffOn (selectedWindowGaugedComplexGraph_smooth G u σ s n)).contDiffOn
  have hShift (n : ℕ) : MapsTo (fun z : ℂ ↦ z-(s n:ℂ)) complexStrip complexStrip := by
    intro z hz
    simpa only [StripCompactness.complexStrip,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero]
      using hz
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) complexStrip :=
    (hw n).comp (by fun_prop) (hShift n)
  have hShiftD (n : ℕ) {z : ℂ} (hz : z ∈ complexStrip) :
      fderivWithin ℝ (g n) complexStrip z =
        fderivWithin ℝ (w n) complexStrip (z-(s n:ℂ)) := by
    simpa only [g,Complex.ofReal_neg,← sub_eq_add_neg] using
      real_strip_clock_shift_fderivWithin ((hw n).differentiableOn (by simp)) (-s n) hz
  have hN : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
    apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
    change L (LInv q) ∈ ball q 1
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    exact mem_ball_self one_pos
  have hLocal := compact_comparable_affine_eventually_maps hN hc hd hd₀
    (isCompact_closedBall site 1)
  have hBnd : ∀ᶠ n in atTop, ∀ z ∈ ball site 1,
      let x := aff ((s n:ℂ)+c n) (d n) z
      let Dg := ‖fderivWithin ℝ (g n) complexStrip x‖
      continuationBubbleComplexDensity (u (σ n)) x ≤ C*(Dg*(Dg+B)) := by
    filter_upwards [hLocal,hBound] with n hn hBd z hz
    let x := aff ((s n:ℂ)+c n) (d n) z
    let x' := aff (c n) (d n) z
    have hXX : x = x'+(s n:ℂ) := by dsimp [x,x',StableExtraction.planeRescale]; abel
    change continuationBubbleComplexDensity (u (σ n)) x ≤ _
    by_cases hS : x ∈ complexStrip
    · have hD := hShiftD n hS
      have hShift' : x-(s n:ℂ) = x' := by rw [hXX,add_sub_cancel_right]
      rw [hShift'] at hD
      have hQ := hBd x' (hn (ball_subset_closedBall hz))
      change continuationBubbleComplexDensity (u (σ n)) (x'+(s n:ℂ)) ≤ _ at hQ
      rw [← hXX] at hQ
      change continuationBubbleComplexDensity (u (σ n)) x ≤
        C*(‖fderivWithin ℝ (g n) complexStrip x‖ * (‖fderivWithin ℝ (g n) complexStrip x‖+B))
      rw [hD]
      exact hQ
    · have hOS : x ∉ L ⁻¹' openStrip := fun h ↦ hS (Ioo_subset_Icc_self h)
      simp only [continuationBubbleComplexDensity,indicator_of_notMem hOS]
      positivity
  obtain ⟨τ,b₀,ε,R,hτ,_,hb₀S,hε,hε₀,hRel,hεRel,hR,hRRel,hGrad⟩ :=
    exists_normalized_native_descendant_of_parent_concentration (u ∘ σ) strictMono_id
      s c (fun n ↦ (hd n).ne') hd₀ (g := g) hg site hη hC hB
      (by simpa only [id_eq,Function.comp_apply] using hBnd)
      (by simpa only [id_eq,Function.comp_apply] using hMass)
  let b (n : ℕ) := b₀ n-(s (τ n):ℂ)
  have hbS (n : ℕ) : b n ∈ complexStrip := hShift (τ n) (hb₀S n)
  have hdC : Tendsto (fun n ↦ (d (τ n):ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (hd₀.comp hτ.tendsto_atTop)
  have hShiftRel : Tendsto (fun n ↦ (b n-c (τ n))/(d (τ n):ℂ)) atTop (𝓝 site) := by
    refine hRel.congr fun n ↦ ?_
    congr 1
    dsimp [b]
    abel
  have hDiff : Tendsto (fun n ↦ b n-c (τ n)) atTop (𝓝 0) := by
    have h := hShiftRel.mul hdC
    rw [mul_zero] at h
    exact h.congr fun n ↦ div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hd (τ n)).ne')
  have hb : Tendsto b atTop (𝓝 (LInv q)) := by
    have h := hDiff.add (hc.comp hτ.tendsto_atTop)
    rw [zero_add] at h
    exact h.congr fun n ↦ sub_add_cancel _ _
  have hR₀ : Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0) := by
    have h := hRRel.mul (hd₀.comp hτ.tendsto_atTop).abs
    rw [abs_zero,mul_zero] at h
    exact h.congr fun n ↦ div_mul_cancel₀ _ (abs_ne_zero.2 (hd (τ n)).ne')
  refine ⟨τ,b,ε,R,hτ,hσ.comp hτ,hbS,hε,hb,hε₀,hShiftRel,
    hεRel.congr (fun n ↦ by rw [abs_of_pos (hd (τ n))]),hR,hR₀,?_⟩
  filter_upwards [hGrad] with n hn
  have hNrm := hn.1
  change ε n * ‖fderivWithin ℝ (g (τ n)) complexStrip (b₀ n)‖ = 1 at hNrm
  rw [hShiftD (τ n) (hb₀S n)] at hNrm
  refine ⟨hNrm,?_⟩
  intro z hz hDist
  let z' := z+(s (τ n):ℂ)
  have hz' : z' ∈ complexStrip := by
    simpa only [z',StripCompactness.complexStrip,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero]
      using hz
  have hZi : z'-(s (τ n):ℂ) = z := add_sub_cancel_right _ _
  have hDist' : dist (b₀ n) z' ≤ ε n*R n := by
    have h := hDist
    rw [← dist_add_right (b n) z (s (τ n):ℂ),show b n+(s (τ n):ℂ)=b₀ n from sub_add_cancel _ _] at h
    exact h
  have hBd := hn.2 z' hz' hDist'
  change ε n * ‖fderivWithin ℝ (g (τ n)) complexStrip z'‖ ≤ 2 at hBd
  rw [hShiftD (τ n) hz',hZi] at hBd
  exact hBd

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_shifted_smaller_charge_concentrates_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_shifted_smaller_charge_concentrates_original

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_gauged_smaller_lens_hofer_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_gauged_smaller_lens_hofer_normalization
