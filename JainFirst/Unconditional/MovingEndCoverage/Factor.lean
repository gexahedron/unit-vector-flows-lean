module

public import JainFirst.Unconditional.MovingEndInverse.ParameterAE
public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core
import all JainFirst.StripGluingQuasilinear

/-! The derivative of a factored section is read from the original L4
derivative. The factor at zero is evaluated on the fixed direction.
Neither measurability of a choice of coordinate charts nor a Banach
derivative of their pointwise evaluation is needed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.StripGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {X J V Y α : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace α] {μ : Measure α}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : X → Lp Y p μ) (L : X →L[ℝ] Lp J p μ)
  (w : α → X →L[ℝ] V) (G : α → V → J →L[ℝ] Y)

/-- The state and the actual parameter increment both enter the argument
of the factor. The parameter is localized in the jet operator L. -/
def Factors (x : X) : Prop :=
  ∀ᵐ z ∂μ, F x z - F 0 z = G z (w z x) (L x z)

theorem close_factor {S : Set X} {x : X} (hx : x ∈ closure S)
    (hf : ContinuousAt F x) (hg : ∀ᵐ z ∂μ, ContinuousAt (G z) (w z x))
    (h : ∀ y ∈ S, Factors F L w G y) : Factors F L w G x := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨a,ha,hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hf.tendsto.comp ht)).exists_seq_tendsto_ae
  obtain ⟨b,hb,hbe⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((L.continuous.tendsto x).comp (ht.comp ha.tendsto_atTop))).exists_seq_tendsto_ae
  have he (n : ℕ) := h (u n) (hu n)
  filter_upwards [hae,hbe,hg,ae_all_iff.2 he] with z h₁ h₂ h₃ h₄
  have hw := (w z).continuous.tendsto x |>.comp
    (ht.comp (ha.tendsto_atTop.comp hb.tendsto_atTop))
  have happ : Continuous (fun p : (J →L[ℝ] Y) × J ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact tendsto_nhds_unique_of_eventuallyEq
    ((h₁.comp hb.tendsto_atTop).sub_const (F 0 z)) ((happ.tendsto _).comp ((h₃.tendsto.comp hw).prodMk_nhds h₂))
    (Eventually.of_forall fun n ↦ h₄ (a (b n)))

theorem derivative_factor (hf : DifferentiableAt ℝ F 0)
    (hg : ∀ᵐ z ∂μ, ContinuousAt (G z) 0)
    (h : ∀ᶠ x in 𝓝 (0 : X), Factors F L w G x) (k : X) :
    ∀ᵐ z ∂μ, fderiv ℝ F 0 k z = G z 0 (L k z) := by
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let d (n : ℕ) := t n • k
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [zero_smul] using htlim.smul_const k
  have hk : Tendsto (fun n ↦ (t n)⁻¹ • d n) atTop (𝓝 k) := by
    exact tendsto_const_nhds.congr fun n ↦ by
      simp only [d,smul_smul,inv_mul_cancel₀ (ht n).ne',one_smul]
  let Q (n : ℕ) := (t n)⁻¹ • (F (d n) - F 0)
  have hlim : Tendsto Q atTop (𝓝 (fderiv ℝ F 0 k)) := by
    have hh := (hasFDerivWithinAt_univ.2 hf.hasFDerivAt).lim hd
      (.of_forall fun _ ↦ mem_univ _) hk
    exact hh.congr fun n ↦ by simp only [Q,zero_add]
  obtain ⟨a,ha,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have he (n : ℕ) : ∀ᵐ z ∂μ, Factors F L w G (d n) → Q n z = G z (w z (d n)) (L k z) := by
    by_cases h₀ : Factors F L w G (d n)
    · have hJ : ∀ᵐ z ∂μ, L (d n) z = t n • L k z := by
        rw [show L (d n) = t n • L k from map_smul L _ _]
        exact Lp.coeFn_smul _ _
      filter_upwards [h₀,hJ,Lp.coeFn_smul (t n)⁻¹ (F (d n) - F 0),Lp.coeFn_sub (F (d n)) (F 0)]
        with z hz hj hf₁ hf₂ _
      unfold Q
      rw [hf₁,Pi.smul_apply,hf₂,Pi.sub_apply,hz,hj,map_smul,inv_smul_smul₀ (ht n).ne']
    exact Eventually.of_forall fun _ ht' ↦ (h₀ ht').elim
  filter_upwards [hae,hg,ae_all_iff.2 he] with z h₁ h₂ h₃
  have hw : Tendsto (fun n ↦ w z (d (a n))) atTop (𝓝 0) := by
    simpa only [map_zero,comp_def] using
      ((w z).continuous.tendsto 0).comp (hd.comp ha.tendsto_atTop)
  refine tendsto_nhds_unique_of_eventuallyEq h₁
    (((ContinuousLinearMap.apply ℝ Y (L k z)).continuous.tendsto _).comp (h₂.tendsto.comp hw)) ?_
  filter_upwards [ha.tendsto_atTop.eventually (hd.eventually h)] with n hn
  exact h₃ (a n) hn

end JainFirst.Unconditional.MovingEndCoverage
