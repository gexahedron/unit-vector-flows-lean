module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The Fréchet derivative of a section known only on a dense core (package X5, step C1)

A map `f : X → Lᵖ(E)` differentiable at `b₀` whose values on a dense core are a pointwise (Nemytskii)
expression `z ↦ N z (ι b z)` of a linear "jet" readout `ι : X → Lᵖ(V)`: if `N z` is differentiable at the
jet of `b₀` for almost every `z`, the derivative is the pointwise derivative,
`T k =ᵐ z ↦ D z (ι k z)`, for **every** direction `k`. Nothing is assumed about `f` off the core except
differentiability at `b₀`; the proof follows core points along a sequence and extracts almost everywhere
convergent subsequences.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false

variable {α X V E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pointwise derivative from a core formula.** -/
theorem fderiv_ae_of_core_formula (ι : X →L[ℝ] Lp V p μ) (f : X → Lp E p μ)
    (T : X →L[ℝ] Lp E p μ) {b₀ : X} (hf : HasFDerivAt f T b₀) {R core : Set X} (hR : IsOpen R)
    (hb₀ : b₀ ∈ R) (hRc : R ⊆ closure core) (hb₀c : b₀ ∈ core)
    (N : α → V → E) (D : α → V →L[ℝ] E)
    (hN : ∀ b ∈ core, (f b : α → E) =ᵐ[μ] fun z ↦ N z (ι b z))
    (hD : ∀ᵐ z ∂μ, HasFDerivAt (N z) (D z) (ι b₀ z)) (k : X) :
    (T k : α → E) =ᵐ[μ] fun z ↦ D z (ι k z) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hR b₀ hb₀
  set c : ℝ := ε / (2 * (‖k‖ + 1)) with hc
  have hcpos : 0 < c := by positivity
  let t : ℕ → ℝ := fun n ↦ c / ((n : ℝ) + 1)
  have htpos (n : ℕ) : 0 < t n := by positivity
  have htlim : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
    rw [mul_zero] at h
    exact h.congr fun n ↦ by simp only [t]; ring
  have hmemR (n : ℕ) : b₀ + t n • k ∈ R := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (htpos n).le]
    have h1 : t n ≤ c := div_le_self hcpos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : c * ‖k‖ < ε := by
      rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg k]
    calc t n * ‖k‖ ≤ c * ‖k‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg k)
      _ < ε := h2
  have hclose (n : ℕ) := Metric.mem_closure_iff.1 (hRc (hmemR n)) (t n ^ 2) (by positivity [htpos n])
  choose b hbcore hbdist using hclose
  let d : ℕ → X := fun n ↦ b n - b₀
  have hcd (n : ℕ) : ‖(t n)⁻¹ • d n - k‖ < t n := by
    have he : (t n)⁻¹ • d n - k = (t n)⁻¹ • (b n - (b₀ + t n • k)) := by
      simp only [d, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (htpos n).ne', one_smul]
      abel
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (htpos n).le), ← dist_eq_norm, dist_comm]
    calc (t n)⁻¹ * dist (b₀ + t n • k) (b n) < (t n)⁻¹ * t n ^ 2 :=
          mul_lt_mul_of_pos_left (hbdist n) (inv_pos.2 (htpos n))
      _ = t n := by field_simp
  have hcdlim : Tendsto (fun n ↦ (t n)⁻¹ • d n) atTop (𝓝 k) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hcd n).le) htlim
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have h := htlim.smul hcdlim
    rw [zero_smul] at h
    refine h.congr fun n ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (htpos n).ne', one_smul]
  have hF : Tendsto (fun n ↦ (t n)⁻¹ • (f (b n) - f b₀)) atTop (𝓝 (T k)) := by
    have h := (hasFDerivWithinAt_univ.2 hf).lim hdlim (.of_forall fun _ ↦ mem_univ _) hcdlim
    refine h.congr fun n ↦ ?_
    simp only [d, add_sub_cancel]
  have hG : Tendsto (fun n ↦ ι ((t n)⁻¹ • d n)) atTop (𝓝 (ι k)) :=
    (ι.continuous.tendsto k).comp hcdlim
  obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hG.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hFpt (n : ℕ) : ((t n)⁻¹ • (f (b n) - f b₀) : Lp E p μ) =ᵐ[μ]
      fun z ↦ (t n)⁻¹ • (N z (ι (b n) z) - N z (ι b₀ z)) := by
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (f (b n) - f b₀), Lp.coeFn_sub (f (b n)) (f b₀),
      hN (b n) (hbcore n), hN b₀ hb₀c] with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄]
  have hGpt (n : ℕ) : (ι ((t n)⁻¹ • d n) : α → V) =ᵐ[μ]
      fun z ↦ (t n)⁻¹ • (ι (b n) z - ι b₀ z) := by
    have he : ι ((t n)⁻¹ • d n) = (t n)⁻¹ • (ι (b n) - ι b₀) := by
      simp only [d, map_smul, map_sub]
    rw [he]
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (ι (b n) - ι b₀), Lp.coeFn_sub (ι (b n)) (ι b₀)]
      with z h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply]
  filter_upwards [hae₁, hae₂, ae_all_iff.2 hFpt, ae_all_iff.2 hGpt, hD] with z h₁ h₂ h₃ h₄ h₅
  let φ : ℕ → ℕ := ns₁ ∘ ns₂
  have hlim₁ : Tendsto (fun i ↦ (t (φ i))⁻¹ • (N z (ι (b (φ i)) z) - N z (ι b₀ z))) atTop
      (𝓝 (T k z)) := by
    have h := h₁.comp hns₂.tendsto_atTop
    refine h.congr fun i ↦ ?_
    simp only [comp_apply, φ]
    exact h₃ _
  have hy : Tendsto (fun i ↦ (t (φ i))⁻¹ • (ι (b (φ i)) z - ι b₀ z)) atTop (𝓝 (ι k z)) := by
    refine h₂.congr fun i ↦ ?_
    simp only [comp_apply, φ]
    exact h₄ _
  have hdz : Tendsto (fun i ↦ ι (b (φ i)) z - ι b₀ z) atTop (𝓝 0) := by
    have ht : Tendsto (fun i ↦ t (φ i)) atTop (𝓝 0) :=
      htlim.comp (hns₁.tendsto_atTop.comp hns₂.tendsto_atTop)
    have h := ht.smul hy
    rw [zero_smul] at h
    refine h.congr fun i ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (htpos _).ne', one_smul]
  have hlim₂ := (hasFDerivWithinAt_univ.2 h₅).lim hdz (.of_forall fun _ ↦ mem_univ _) hy
  have hlim₂' : Tendsto (fun i ↦ (t (φ i))⁻¹ • (N z (ι (b (φ i)) z) - N z (ι b₀ z))) atTop
      (𝓝 (D z (ι k z))) := by
    refine hlim₂.congr fun i ↦ ?_
    simp only [add_sub_cancel]
  exact tendsto_nhds_unique hlim₁ hlim₂'

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy
