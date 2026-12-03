module

public import JainFirst.Floer.MinimalDiscSupportedCoefficientEval
import all JainFirst.Floer.MinimalDiscSupportedCoefficientEval
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Small spatial coefficient jets give small actual Banach parameters

Multiplication by one fixed smooth cutoff, equal to one on the desired
coordinate window, converts uniform C¹ convergence into convergence in the
literal supported C¹ coefficient norm. There is no parameter-path premise.
-/

public noncomputable section

open Filter Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Compacts E}

private def mkSupportedC1Field (f : E → F) (hf : ContDiff ℝ 1 f) (hK : support f ⊆ K) :
    SupportedC1Field E F K :=
  NormedContDiffMapSupportedIn.ofContDiffMapSupportedIn
    (ContDiffMapSupportedIn.of_support_subset hf hK)

/-- The actual supported parameter formed by multiplying a spatial coefficient
by a fixed cutoff. -/
def supportedC1Cutoff (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ) (hχK : support χ ⊆ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) : SupportedC1Field E F K :=
  mkSupportedC1Field (χ • f) (hχ.smul hf) fun x hx ↦ hχK <| by
    intro h
    apply hx
    change χ x • f x = 0
    rw [h, zero_smul]

@[simp] theorem supportedC1Cutoff_apply (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχK : support χ ⊆ K) (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    supportedC1Cutoff χ hχ hχK f hf x = χ x • f x := by
  simp [supportedC1Cutoff, mkSupportedC1Field]

/-- Uniform value and first-derivative convergence on the cutoff support give
strong convergence of the actual cutoff parameters in supported C¹ norm. -/
theorem tendsto_supportedC1Cutoff_zero_of_bounds (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχK : support χ ⊆ K) {ι : Type*} {l : Filter ι} (f : ι → E → F)
    (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hval : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, ‖f i x‖ ≤ ε)
    (hder : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, ‖fderiv ℝ (f i) x‖ ≤ ε) :
    Tendsto (fun i ↦ supportedC1Cutoff χ hχ hχK (f i) (hf i)) l
      (𝓝 (0 : SupportedC1Field E F K)) := by
  let θ := mkSupportedC1Field χ hχ hχK
  let C := ‖θ‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := (ε / 4) / C
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : C * δ = ε / 4 := (mul_comm _ _).trans (div_mul_cancel₀ _ hC.ne')
  filter_upwards [hval δ hδ, hder δ hδ] with i hi hd
  have hNorm : ‖supportedC1Cutoff χ hχ hχK (f i) (hf i)‖ ≤ ε / 2 := by
    apply (NormedContDiffMapSupportedIn.norm_le_iff _ (by positivity)).2
    intro j hj x hx
    have hb : ‖χ x‖ ≤ C := (norm_supportedC1_apply_le θ x).trans
      (le_add_of_nonneg_right zero_le_one)
    have hb' : ‖fderiv ℝ χ x‖ ≤ C := (norm_supportedC1_fderiv_le θ x).trans
      (le_add_of_nonneg_right zero_le_one)
    have hfx : ‖f i x‖ ≤ δ := hi x hx
    have hdx : ‖fderiv ℝ (f i) x‖ ≤ δ := hd x hx
    have he : ⇑(supportedC1Cutoff χ hχ hχK (f i) (hf i)) = χ • f i :=
      funext (supportedC1Cutoff_apply χ hχ hχK (f i) (hf i))
    rw [he]
    have h01 : j = 0 ∨ j = 1 := by omega
    rcases h01 with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]
      change ‖χ x • f i x‖ ≤ ε / 2
      rw [norm_smul]
      exact (mul_le_mul hb hfx (norm_nonneg _) hC.le).trans (by linarith)
    · rw [norm_iteratedFDeriv_one, fderiv_smul
        (hχ.differentiable (by simp) x) ((hf i).differentiable (by simp) x)]
      apply (norm_add_le _ _).trans
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      have hA := mul_le_mul hb hdx (norm_nonneg _) hC.le
      have hB := mul_le_mul hb' hfx (norm_nonneg _) hC.le
      linarith
  rw [dist_zero_right]
  exact hNorm.trans_lt (by linarith)

/-- The uniform-convergence formulation of the supported C¹ estimate. -/
theorem tendsto_supportedC1Cutoff_zero (χ : E → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχK : support χ ⊆ K) {ι : Type*} {l : Filter ι} (f : ι → E → F)
    (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hval : TendstoUniformlyOn f 0 l (K : Set E))
    (hder : TendstoUniformlyOn (fun i ↦ fderiv ℝ (f i)) 0 l (K : Set E)) :
    Tendsto (fun i ↦ supportedC1Cutoff χ hχ hχK (f i) (hf i)) l
      (𝓝 (0 : SupportedC1Field E F K)) := by
  apply tendsto_supportedC1Cutoff_zero_of_bounds χ hχ hχK f hf
  · intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.1 hval ε hε).mono fun i hi x hx ↦ by
      simpa only [Pi.zero_apply, dist_zero_left, dist_zero_right] using (hi x hx).le
  · intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.1 hder ε hε).mono fun i hi x hx ↦ by
      simpa only [Pi.zero_apply, dist_zero_left, dist_zero_right] using (hi x hx).le

end JainFirst.Floer
