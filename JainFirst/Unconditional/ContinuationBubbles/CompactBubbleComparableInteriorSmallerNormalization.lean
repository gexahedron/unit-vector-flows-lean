module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorSmallerShift
public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsNative
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation

/-! Normalize an actual retained original energy concentration at
an o(lens-scale) probe. The output has a genuine smaller positive
Hofer scale, preserves the finite lens attachment, and uses the
literal selected shifted graph in the downstream sphere theorem. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- A moving positively charged small ball, written in the original
complex source (its energy is the original physical measure), supplies
true concentration at its finite lens limiting coordinate. -/
theorem compact_smaller_moving_probe_concentrates
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) {b y : ℕ → ℂ} {d r : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hCharge : ∀ᶠ n in atTop, η ≤ ∫ z in ball (planeRescale (b n) (d n) (y n)) (d n*r n),
      continuationBubbleComplexDensity (u (σ n)) z) :
    ∀ t > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball q t,
      affineDensityPullback (b n) (d n) (continuationBubbleComplexDensity (u (σ n))) z := by
  intro t ht
  have hD : Tendsto (fun n ↦ dist (y n) q) atTop (𝓝 (dist q q)) := hy.dist tendsto_const_nhds
  rw [dist_self] at hD
  have hSmall : ∀ᶠ n in atTop, r n + dist (y n) q < t := by
    exact (by simpa only [zero_add] using hr.add hD :
      Tendsto (fun n ↦ r n + dist (y n) q) atTop (𝓝 0)).eventually (Iio_mem_nhds ht)
  filter_upwards [hSmall,hCharge] with n hn hC
  let V := ball q t
  let Q := StripCompactness.affineFootprint (b n) (d n) V
  let f := continuationBubbleComplexDensity (u (σ n))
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
    setIntegral_mono_set (continuationBubbleComplexDensity_integrable (u (σ n))).integrableOn
      (Eventually.of_forall (continuationBubbleComplexDensity_nonneg (u (σ n)))) hSub.eventuallySubset
  exact (hC.trans hGe).trans_eq (by
    simpa only [Q,V,affineDensityPullback,planeRescale,Complex.real_smul] using
      StripCompactness.integral_affineFootprint (K := ball q t) isOpen_ball.measurableSet
        (b n) (hd n).ne' f)

/-- Hofer normalize the actual positive smaller original charge, and
translate back to the *same* exact selected local level. The original
normalized centre is retained without changing its lens offset. -/
theorem compact_normalized_smaller_lens_from_original_charge
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (a : ℕ → ℝ)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    {b y : ℕ → ℂ} {d r : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {p : R2} (hb : Tendsto (fun n ↦ b n - (a n : ℂ)) atTop (𝓝 (LInv p)))
    (hd₀ : Tendsto d atTop (𝓝 0))
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hCharge : ∀ᶠ n in atTop, η ≤ ∫ z in ball (planeRescale (b n) (d n) (y n)) (d n*r n),
      continuationBubbleComplexDensity (u (σ n)) z) :
    ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 (LInv p)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((a (τ n) : ℂ) + c n-b (τ n))/(d (τ n) : ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ ε n/d (τ n)) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n*R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u (σ ∘ τ) (a ∘ τ) n)
          complexStrip (c n)‖ = 1 ∧
        ∀ z ∈ complexStrip, dist (c n) z ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (Prod.map (id : R2 → R2) ι ∘ compactSelectedPhysicalGraph u (σ ∘ τ) (a ∘ τ) n)
            complexStrip z‖ ≤ 2 := by
  let g (n : ℕ) := originalEmbeddedBubbleGraph ι (u n)
  let he := compact_bubble_native_embedding (E := E)
  obtain ⟨C,hC,B,hB,hBd⟩ := exists_original_physical_graph_density_bound_on_exact_tails
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u he.isEmbedding he.isImmersion
    isCompact_univ (fun _ ↦ mapsTo_univ _ _) hCut hNeg hPos
  have hMass := compact_smaller_moving_probe_concentrates u σ hd hy hr hCharge
  have hMass' : ∀ t > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball q t,
      affineDensityPullback (((0 : ℝ) : ℂ)+b n) (d n) (continuationBubbleComplexDensity (u (σ n))) z := by
    simpa only [Complex.ofReal_zero,zero_add] using hMass
  obtain ⟨τ,c₁,ε,R,hτ,_,hcS,hε,hε₀,hRelative,hεrel,hR,hRrel,hScale⟩ :=
    exists_normalized_native_descendant_of_parent_concentration u hσ (fun _ ↦ 0) b
      (fun n ↦ (hd n).ne') hd₀ (g := g)
      (fun n ↦ originalEmbeddedBubbleGraph_smooth he.isImmersion.contMDiff (u n))
      q hη hC hB (Eventually.of_forall fun n z _ ↦ hBd (σ n) _) hMass'
  let c (n : ℕ) := c₁ n - (a (τ n) : ℂ)
  have hc (n : ℕ) : c n ∈ complexStrip := by
    simpa only [c,StripCompactness.complexStrip,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero]
      using hcS n
  have hT := hτ.tendsto_atTop
  have hRel : Tendsto (fun n ↦ (c₁ n-b (τ n))/(d (τ n) : ℂ)) atTop (𝓝 q) := by
    simpa only [Complex.ofReal_zero,zero_add] using hRelative
  have hdC : Tendsto (fun n ↦ (d (τ n) : ℂ)) atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ (d ∘ τ)) atTop (𝓝 0)
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (hd₀.comp hT)
  have hDiff : Tendsto (fun n ↦ c₁ n-b (τ n)) atTop (𝓝 0) := by
    refine (by simpa only [mul_zero] using hRel.mul hdC :
      Tendsto (fun n ↦ (c₁ n-b (τ n))/(d (τ n) : ℂ)*(d (τ n) : ℂ)) atTop (𝓝 0)).congr ?_
    intro n
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hd (τ n)).ne')]
  have hc0 : Tendsto c atTop (𝓝 (LInv p)) := by
    refine (by simpa only [zero_add,Function.comp_apply] using hDiff.add (hb.comp hT) :
      Tendsto (fun n ↦ (c₁ n-b (τ n)) + (b (τ n)-(a (τ n) : ℂ))) atTop (𝓝 (LInv p))).congr ?_
    intro n
    dsimp [c]
    ring
  have hR0 : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) := by
    have hh := hRrel.mul ((hd₀.comp hT).abs)
    simp only [abs_zero,mul_zero] at hh
    exact hh.congr fun n ↦ div_mul_cancel₀ _ (abs_ne_zero.2 (hd (τ n)).ne')
  refine ⟨τ,c,ε,R,hτ,hc,hε,hc0,hε₀,?_,
    hεrel.congr (fun n ↦ by rw [abs_of_pos (hd (τ n))]),hR,hR0,?_⟩
  · refine hRel.congr fun n ↦ ?_
    congr 1
    dsimp [c]
    abel
  · filter_upwards [hScale] with n hn
    refine ⟨?_,fun z hz hDist ↦ ?_⟩
    · rw [compact_selected_originalEmbeddedGraph_fderivWithin_shift u (σ ∘ τ) (a ∘ τ) n (hc n)]
      simpa only [Function.comp_apply,c,sub_add_cancel,g] using hn.1
    · rw [compact_selected_originalEmbeddedGraph_fderivWithin_shift u (σ ∘ τ) (a ∘ τ) n hz]
      have hz' : z + (a (τ n) : ℂ) ∈ complexStrip := by
        simpa only [StripCompactness.complexStrip,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero]
          using hz
      have hDist' : dist (c₁ n) (z + (a (τ n) : ℂ)) ≤ ε n * R n := by
        rw [← dist_add_right (c n) z (a (τ n) : ℂ),show c n + (a (τ n) : ℂ) = c₁ n from sub_add_cancel _ _] at hDist
        exact hDist
      exact hn.2 _ hz' hDist'

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_smaller_moving_probe_concentrates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_smaller_moving_probe_concentrates

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_normalized_smaller_lens_from_original_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_normalized_smaller_lens_from_original_charge
