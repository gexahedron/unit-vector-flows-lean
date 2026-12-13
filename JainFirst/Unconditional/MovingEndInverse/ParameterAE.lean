module

public import JainFirst.Unconditional.MovingEndInverse.Separate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Pointwise comparison of parameter derivatives from the actual sections at nearby parameters. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open MeasureTheory
open scoped ENNReal

variable {α V : Type} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Differentiation commutes with the pointwise comparison on the chosen region.
Only the differences have to agree, so the restored offset need not vanish. -/
theorem parameter_derivative_ae
    (f g : ℝ → Lp V p μ) (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (m : α → V →L[ℝ] V) (S : Set α)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ᵐ z ∂μ, z ∈ S →
      f t z - f 0 z = m z (g t z - g 0 z)) (k : ℝ) :
    ∀ᵐ z ∂μ, z ∈ S → fderiv ℝ f 0 k z = m z (fderiv ℝ g 0 k z) := by
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let d (n : ℕ) := t n • k
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [zero_smul] using htlim.smul_const k
  have hk : Tendsto (fun n ↦ (t n)⁻¹ • d n) atTop (𝓝 k) := by
    exact tendsto_const_nhds.congr fun n ↦ by
      simp only [d,smul_smul,inv_mul_cancel₀ (ht n).ne',one_smul]
  let Q (u : ℝ → Lp V p μ) (n : ℕ) := (t n)⁻¹ • (u (d n) - u 0)
  have hlim (u : ℝ → Lp V p μ) (hu : DifferentiableAt ℝ u 0) :
      Tendsto (Q u) atTop (𝓝 (fderiv ℝ u 0 k)) := by
    have hh := (hasFDerivWithinAt_univ.2 hu.hasFDerivAt).lim hd
      (.of_forall fun _ ↦ mem_univ _) hk
    exact hh.congr fun n ↦ by simp only [Q,zero_add]
  obtain ⟨a,ha,hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hlim f hf)).exists_seq_tendsto_ae
  obtain ⟨b,hb,hbe⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hlim g hg).comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have he (n : ℕ) : ∀ᵐ z ∂μ, z ∈ S →
      (∀ᵐ w ∂μ, w ∈ S → f (d n) w - f 0 w = m w (g (d n) w - g 0 w)) →
        Q f n z = m z (Q g n z) := by
    by_cases h₀ : ∀ᵐ w ∂μ, w ∈ S → f (d n) w - f 0 w = m w (g (d n) w - g 0 w)
    · filter_upwards [h₀,Lp.coeFn_smul (t n)⁻¹ (f (d n) - f 0),Lp.coeFn_sub (f (d n)) (f 0),
        Lp.coeFn_smul (t n)⁻¹ (g (d n) - g 0),Lp.coeFn_sub (g (d n)) (g 0)]
        with z hz hf₁ hf₂ hg₁ hg₂ hs _
      unfold Q
      rw [hf₁,Pi.smul_apply,hf₂,Pi.sub_apply,hz hs,hg₁,Pi.smul_apply,hg₂,Pi.sub_apply,map_smul]
    · exact Eventually.of_forall fun _ _ ht' ↦ (h₀ ht').elim
  filter_upwards [hae,hbe,ae_all_iff.2 he] with z h₁ h₂ h₃ hs
  have h₄ := (m z).continuous.continuousAt.tendsto.comp h₂
  refine tendsto_nhds_unique_of_eventuallyEq (h₁.comp hb.tendsto_atTop) h₄ ?_
  filter_upwards [(ha.tendsto_atTop.comp hb.tendsto_atTop).eventually (hd.eventually h)]
    with n hn
  exact h₃ (a (b n)) hs hn

end JainFirst.Unconditional.MovingEndInverse
