module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCovariantDerivative
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! The exact *linear* Hamiltonian transport is enough to identify the
full frozen physical zeroth term. No nonlinear reconstruction or
right-inverse assumption on the compact tube is needed here. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- At the literal frozen chord, compare the actual tube's frozen ambient
fibre derivative with the same chord's ambient Hamiltonian trajectories
from displaced initial data. Their actual tangent images coincide by the
Hamiltonian differential. The exact ODE and mixed derivative produce the
covariant zeroth cancellation in the original physical coordinates. -/
theorem frozenHamiltonian_variational_cancellation
    (Y : ℝ × V → A) (F : ℝ → V →L[ℝ] A) (T : ℝ → V →L[ℝ] V)
    (X : A → A) (J : A →L[ℝ] A) (K : A →L[ℝ] V)
    (t : ℝ) (hY : ContDiffAt ℝ 2 Y (t, (0 : V)))
    (hX : DifferentiableAt ℝ X (Y (t,0)))
    (hF : DifferentiableAt ℝ F t) (hT : DifferentiableAt ℝ T t)
    (hFlow : ∀ᶠ x in 𝓝 (0 : V), chartBaseFDeriv Y t x 1 = X (Y (t,x)))
    (hFibre : ∀ᶠ τ in 𝓝 t, ∀ v, F τ (T τ v) = chartFibreFDeriv Y τ 0 v) :
    ∀ v, K (J (F t (fderiv ℝ T t 1 v))) +
      K (J (fderiv ℝ F t 1 (T t v) - fderiv ℝ X (Y (t, 0)) (F t (T t v)))) = 0 := by
  let Y₀ := fun x : V ↦ Y (t,x)
  let Yt := fun x : V ↦ chartBaseFDeriv Y t x
  let DY := fderiv ℝ Yt 0
  let A := chartFibreFDeriv Y t 0
  have hY₀ : HasFDerivAt Y₀ A 0 :=
    ((hY.differentiableAt (by simp)).comp 0
      (hasFDerivAt_insertFibre t (0 : V)).differentiableAt).hasFDerivAt
  have hYt : HasFDerivAt Yt DY 0 :=
    (hasFDerivAt_chartBaseFDeriv_fibre hY).differentiableAt.hasFDerivAt
  have hYt1 : HasFDerivAt (fun x ↦ Yt x 1) (DY.flip 1) 0 := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hYt.clm_apply (hasFDerivAt_const (1 : ℝ) (0 : V))
  have hX' : HasFDerivAt (fun x ↦ X (Y₀ x)) ((fderiv ℝ X (Y (t,0))).comp A) 0 :=
    hX.hasFDerivAt.comp 0 hY₀
  have hEq : (fun x ↦ Yt x 1) =ᶠ[𝓝 (0 : V)] (fun x ↦ X (Y₀ x)) := hFlow
  have hDX : DY.flip 1 = (fderiv ℝ X (Y (t,0))).comp A :=
    hYt1.fderiv.symm.trans (hEq.fderiv_eq.trans hX'.fderiv)
  intro v
  have hTv : HasFDerivAt (fun τ : ℝ ↦ T τ v) ((fderiv ℝ T t).flip v) t := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using hT.hasFDerivAt.clm_apply (hasFDerivAt_const v t)
  have hProd := hF.hasFDerivAt.clm_apply hTv
  have hG := (hasFDerivAt_chartFibreFDeriv_base hY).differentiableAt.hasFDerivAt
  have hGv : HasFDerivAt (fun τ ↦ chartFibreFDeriv Y τ 0 v)
      ((fderiv ℝ (fun τ ↦ chartFibreFDeriv Y τ 0) t).flip v) t := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using hG.clm_apply (hasFDerivAt_const v t)
  have hfE : (fun τ ↦ F τ (T τ v)) =ᶠ[𝓝 t] (fun τ ↦ chartFibreFDeriv Y τ 0 v) :=
    hFibre.mono fun τ hτ ↦ hτ v
  have hDiff := hProd.fderiv.symm.trans (hfE.fderiv_eq.trans hGv.fderiv)
  have hAt := DFunLike.congr_fun hDiff (1 : ℝ)
  change F t (fderiv ℝ T t 1 v) + fderiv ℝ F t 1 (T t v) =
    fderiv ℝ (fun τ ↦ chartFibreFDeriv Y τ 0) t 1 v at hAt
  rw [chart_mixed_fderiv_eq hY 1 v] at hAt
  have hDXv := DFunLike.congr_fun hDX v
  change DY v 1 = fderiv ℝ X (Y (t,0)) (A v) at hDXv
  have hv := hFibre.self_of_nhds v
  change F t (T t v) = A v at hv
  change F t (fderiv ℝ T t 1 v) + fderiv ℝ F t 1 (T t v) = DY v 1 at hAt
  rw [hDXv, ← hv] at hAt
  rw [← map_add, ← map_add, ← add_sub_assoc, hAt, sub_self, map_zero, map_zero]

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
