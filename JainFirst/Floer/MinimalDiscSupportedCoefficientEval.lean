module

public import TauCeti.Analysis.Distribution.TestFunction.Banach
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import all TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# Joint C¹ evaluation in the actual supported coefficient norm

The parameter space is the genuine supported C¹ Banach space, measuring the
uniform value and first derivative. Its joint evaluation has the exact
parameter-value and spatial-derivative linearization. This permits nearby
weak sections to use small coefficient fields, rather than a preselected
smooth family of physical structures.
-/

public noncomputable section

open Asymptotics Filter Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Compacts E}

/-- The actual supported coefficient parameters in the C¹ norm. -/
abbrev SupportedC1Field (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Compacts E) :=
  NormedContDiffMapSupportedIn E F 1 K

local notation "P" => SupportedC1Field E F K

private theorem norm_supportedC1_apply_le (f : P) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  simpa only [norm_iteratedFDeriv_zero] using f.norm_iteratedFDeriv_le_norm (Nat.zero_le 1) x

private theorem norm_supportedC1_fderiv_le (f : P) (x : E) : ‖fderiv ℝ f x‖ ≤ ‖f‖ := by
  simpa only [norm_iteratedFDeriv_one] using f.norm_iteratedFDeriv_le_norm (le_refl 1) x

/-- Point evaluation is a bounded linear coefficient-parameter reader. -/
def supportedC1EvalL (x : E) : P →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 (fun f ↦ by
        change ‖f x‖ ≤ 1 * ‖f‖
        simpa only [one_mul] using norm_supportedC1_apply_le f x)

@[simp] theorem supportedC1EvalL_apply (x : E) (f : P) : supportedC1EvalL x f = f x := by
  simp [supportedC1EvalL]

private theorem norm_supportedC1EvalL_sub_le (x y : E) :
    ‖(supportedC1EvalL (K := K) (F := F) x) - supportedC1EvalL y‖ ≤ ‖x - y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  have h := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ f.contDiff.differentiable (by simp) z)
    (fun z _ ↦ norm_supportedC1_fderiv_le f z) (mem_univ y) (mem_univ x)
  simpa only [sub_apply, supportedC1EvalL_apply, mul_comm ‖f‖] using h

/-- Evaluation readers vary continuously in operator norm; in fact they are
one-Lipschitz in the position. -/
theorem continuous_supportedC1EvalL : Continuous (supportedC1EvalL (K := K) (F := F)) :=
  (show LipschitzWith 1 (supportedC1EvalL (K := K) (F := F)) from
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        norm_supportedC1EvalL_sub_le (K := K) (F := F) x y).continuous

private theorem continuous_supportedC1_spatialDerivative :
    Continuous (fun p : P × E ↦ fderiv ℝ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  have h₁ : ∀ᶠ q : P × E in 𝓝 p, dist q.1 p.1 < ε / 2 :=
    Metric.tendsto_nhds.1 continuous_fst.continuousAt _ hε₂
  have hf : Continuous (fderiv ℝ (p.1 : E → F)) := (contDiff_one_iff_fderiv.1 p.1.contDiff).2
  have h₂ : ∀ᶠ q : P × E in 𝓝 p,
      dist (fderiv ℝ p.1 q.2) (fderiv ℝ p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.1 (hf.comp continuous_snd).continuousAt _ hε₂
  filter_upwards [h₁, h₂] with q hq hqd
  have hd : dist (fderiv ℝ q.1 q.2) (fderiv ℝ p.1 q.2) ≤ dist q.1 p.1 := by
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [NormedContDiffMapSupportedIn.coe_sub,
      fderiv_sub (q.1.contDiff.differentiable (by simp) q.2) (p.1.contDiff.differentiable (by simp) q.2)]
      using norm_supportedC1_fderiv_le (q.1 - p.1) q.2
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- The precise derivative of evaluation in a coefficient direction and a
spatial direction. -/
def supportedC1EvaluationDerivative (p : P × E) : P × E →L[ℝ] F :=
  (supportedC1EvalL p.2).coprod (fderiv ℝ p.1 p.2)

/-- Joint evaluation has the actual Banach Fréchet derivative. -/
theorem hasFDerivAt_supportedC1Evaluation (p : P × E) :
    HasFDerivAt (fun q : P × E ↦ q.1 q.2) (supportedC1EvaluationDerivative p) p := by
  have hf := (p.1.contDiff.differentiable (by simp) p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ P E).hasFDerivAt
  let L : E → P →L[ℝ] F := supportedC1EvalL
  have hsmall : (fun q : P × E ↦
      (L q.2 - L p.2 : P →L[ℝ] F) (q.1 - p.1)) =o[𝓝 p] fun q ↦ q - p := by
    rw [isLittleO_iff]
    intro c hc
    have h : ∀ᶠ q : P × E in 𝓝 p, dist q.2 p.2 < c :=
      Metric.tendsto_nhds.1 continuous_snd.continuousAt c hc
    filter_upwards [h] with q hq
    calc
      _ ≤ ‖L q.2 - L p.2‖ * ‖q.1 - p.1‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * ‖q.1 - p.1‖ := mul_le_mul_of_nonneg_right
        ((norm_supportedC1EvalL_sub_le (K := K) (F := F) _ _).trans
          (by simpa only [dist_eq_norm] using hq.le)) (norm_nonneg _)
      _ ≤ c * ‖q - p‖ := mul_le_mul_of_nonneg_left (norm_fst_le (q - p)) hc.le
  rw [hasFDerivAt_iff_isLittleO]
  apply (hf.isLittleO.add hsmall).congr_left
  intro q
  simp only [L, supportedC1EvaluationDerivative, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Function.comp_apply,
    Prod.fst_sub, Prod.snd_sub, sub_apply, supportedC1EvalL_apply,
    NormedContDiffMapSupportedIn.coe_sub, Pi.sub_apply]
  abel

/-- The actual coefficient readout is C¹ jointly in the supported C¹ norm
and the spatial position, with no supplied regular parameter path. -/
theorem contDiff_supportedC1Evaluation : ContDiff ℝ 1 (fun p : P × E ↦ p.1 p.2) := by
  apply contDiff_one_iff_fderiv.2
  refine ⟨fun p ↦ (hasFDerivAt_supportedC1Evaluation p).differentiableAt, ?_⟩
  have hd : fderiv ℝ (fun p : P × E ↦ p.1 p.2) = supportedC1EvaluationDerivative :=
    funext fun p ↦ (hasFDerivAt_supportedC1Evaluation p).fderiv
  rw [hd]
  exact ((continuous_supportedC1EvalL.comp continuous_snd).clm_comp
    (continuous_const (y := ContinuousLinearMap.fst ℝ P E))).add
    (continuous_supportedC1_spatialDerivative.clm_comp
      (continuous_const (y := ContinuousLinearMap.snd ℝ P E)))

end JainFirst.Floer
