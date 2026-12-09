module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNativeData
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedGapFootprint
import all JainFirst.Floer.Strip

/-! Original signed half-probe charge transferred into the same clock, without changing its finite nonzero lens position. -/
/-! Exact shrinking signed windows of the original cylindrical selected sequence. The moving gauge is retained and signed graph cutoff area is compared with, not substituted for, the native continuation density. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationRemovable StableExtraction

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

local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- The positive signed half-probe transfers onto the same original clock at
the exact sign-corrected site plus the actual normalized centre drift.
An old finite exceptional set can therefore be tested without inventing a
new anchor or assuming its normalized drift vanishes. -/
theorem signed_half_probe_is_original_ball_charge_at_exact_site
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (top : Bool) (q : R2)
    {c c₀ : ℕ → ℂ} {d r : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 < r n)
    {ℓ : ℂ}
    (hDrift : Tendsto (fun n ↦ (LInv (boundarySourceAffine top q (c₀ n))-c n)/(d n:ℂ)) atTop (𝓝 ℓ))
    {site : ℂ} {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 site))
    {η : ℝ} (hCharge : ∀ᶠ n in atTop,
      let T := originalNeckProbeFootprint (boundarySourceAffine top q) (s n)
        (aff (c₀ n) (d n) '' (HP ∩ closedBall (y n) (r n/2)))
      T ⊆ closedStrip ∧ η ≤ ∫ z in T,continuationDensity D (u (σ n)).map z) :
    ∃ (Y : ℕ → ℂ), Tendsto Y atTop (𝓝 (ℓ + ((if top then -(1:ℝ) else 1):ℂ)*site)) ∧
      ∀ᶠ n in atTop, η ≤ ∫ x in ball (aff (c n) (d n) (Y n)) (d n*r n),
        selectedShiftedBubbleDensity u σ s n x := by
  let B := boundarySourceAffine top q
  let f := Complex.measurableEquivRealProd.symm ∘ B
  let χ : ℝ := if top then -1 else 1
  let v (n : ℕ) := (LInv (B (c₀ n))-c n)/(d n:ℂ)
  let Y (n : ℕ) := v n + (χ:ℂ)*y n
  have hχN : ‖(χ:ℂ)‖ = 1 := by cases top <;> norm_num [χ]
  have hY : Tendsto Y atTop (𝓝 (ℓ+(χ:ℂ)*site)) := hDrift.add (hy.const_mul (χ:ℂ))
  refine ⟨Y,?_,?_⟩
  · cases top <;> simpa [χ] using hY
  have hfP : MeasurePreserving f := Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_boundarySourceAffine top q)
  have hfE : MeasurableEmbedding f := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
    (measurableEmbedding_boundarySourceAffine top q)
  filter_upwards [hCharge] with n hn
  let T := aff (c₀ n) (d n) '' (HP ∩ closedBall (y n) (r n/2))
  have hB (z : ℂ) (hz : z ∈ T) : B z ∈ closedStrip := by
    have hg : B z+(s n,0) ∈ closedStrip := hn.1 (mem_image_of_mem _ hz)
    change (B z).2 ∈ Icc 0 1
    change (B z).2 + (0:ℝ) ∈ Icc 0 1 at hg
    simpa only [add_zero] using hg
  have hNative : η ≤ ∫ z in T,selectedShiftedBubbleDensity u σ s n (f z) :=
    hn.2.trans_eq (integral_original_neck_probe u σ s n (measurePreserving_boundarySourceAffine top q)
      (measurableEmbedding_boundarySourceAffine top q) hB).symm
  have hEq : (∫ z in f '' T,selectedShiftedBubbleDensity u σ s n z) =
      ∫ z in T,selectedShiftedBubbleDensity u σ s n (f z) :=
    hfP.setIntegral_image_emb hfE (selectedShiftedBubbleDensity u σ s n) T
  have hFS (z : ℂ) : f (aff (c₀ n) (d n) z) =
      aff (LInv (B (c₀ n))) (d n*χ) z := by
    have h := congrFun (boundarySourceAffine_comp_planeRescale top q (c₀ n) (d n)) z
    have hh := congrArg LInv h
    change LInv (B (aff (c₀ n) (d n) z)) = aff (LInv (B (c₀ n))) (d n*χ) z
    simpa only [B,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,χ,mul_ite,mul_neg,mul_one]
      using hh
  have hA : aff (c n) (d n) (Y n) = aff (LInv (B (c₀ n))) (d n*χ) (y n) := by
    have hnz : (d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hd n).ne'
    simp only [StableExtraction.planeRescale,Complex.real_smul,Y,v,Complex.ofReal_mul,mul_add]
    rw [mul_comm (d n:ℂ) ((LInv (B (c₀ n))-c n)/(d n:ℂ)),div_mul_cancel₀ _ hnz]
    ring
  have hSub : f '' T ⊆ ball (aff (c n) (d n) (Y n)) (d n*r n) := by
    rintro z ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [hFS,hA,mem_ball,dist_eq_norm]
    change ‖LInv (B (c₀ n))+(d n*χ) • t -
      (LInv (B (c₀ n))+(d n*χ) • y n)‖ < d n*r n
    rw [add_sub_add_left_eq_sub,← smul_sub,Complex.real_smul,norm_mul,Complex.ofReal_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd n),hχN,mul_one]
    have hT : ‖t-y n‖ ≤ r n/2 := by simpa only [dist_eq_norm] using mem_closedBall.1 ht.2
    exact mul_lt_mul_of_pos_left (hT.trans_lt (half_lt_self (hr n))) (hd n)
  exact (hNative.trans_eq hEq.symm).trans (setIntegral_mono_set
    (selected_shifted_bubble_density_control u σ s n).1.integrableOn
    (Eventually.of_forall (selected_shifted_bubble_density_control u σ s n).2.1)
    hSub.eventuallySubset)

/-- A positive smaller half-probe from the signed outer gap is a true
smaller ball charge at the sign-corrected nonzero finite coordinate
in the old sphere-centred gap. The center drift is negligible on the
given width; no new width or chart is selected. -/
theorem signed_mixed_outer_half_probe_is_sphere_centred_ball_charge
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (top : Bool) (q : R2)
    {c c₀ : ℕ → ℂ} {d r : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 < r n)
    (hDrift : Tendsto (fun n ↦ (LInv (boundarySourceAffine top q (c₀ n))-c n)/(d n:ℂ)) atTop (𝓝 0))
    {site : ℂ} (hSite : site ≠ 0) {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 site))
    {η : ℝ} (hCharge : ∀ᶠ n in atTop,
      let T := originalNeckProbeFootprint (boundarySourceAffine top q) (s n)
        (aff (c₀ n) (d n) '' (HP ∩ closedBall (y n) (r n/2)))
      T ⊆ closedStrip ∧ η ≤ ∫ z in T,continuationDensity D (u (σ n)).map z) :
    ∃ (Y : ℕ → ℂ) (z : ℂ), z ≠ 0 ∧ Tendsto Y atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, η ≤ ∫ x in ball (aff (c n) (d n) (Y n)) (d n*r n),
        selectedShiftedBubbleDensity u σ s n x := by
  obtain ⟨Y,hY,hM⟩ := signed_half_probe_is_original_ball_charge_at_exact_site u σ s
    top q hd hr hDrift hy hCharge
  let χ : ℝ := if top then -1 else 1
  have hχ : χ ≠ 0 := by cases top <;> norm_num [χ]
  exact ⟨Y,(χ:ℂ)*site,mul_ne_zero (Complex.ofReal_ne_zero.2 hχ) hSite,
    by cases top <;> simpa [χ] using hY,hM⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_mixed_outer_half_probe_is_sphere_centred_ball_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_mixed_outer_half_probe_is_sphere_centred_ball_charge

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_half_probe_is_original_ball_charge_at_exact_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_half_probe_is_original_ball_charge_at_exact_site
