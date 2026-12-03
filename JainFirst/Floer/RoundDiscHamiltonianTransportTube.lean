module

public import JainFirst.NativeInterface.V2.Tube
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all JainFirst.NativeInterface.V2.Tube
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Literal target transport of a native round-disc tube and its state differential.
The map is the prescribed target diffeomorphism composed with the actual
old tube; neither source jet coordinates nor weights are changed. -/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 95000

variable {E H H' M N W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'}
  [MetricSpace M] [ChartedSpace H M]
  [MetricSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The tube on the transported brane is the literal prescribed image of the
original smooth injective finite tube. No change of Sobolev slots is made. -/
theorem roundDiscHamiltonianTransport_tube (φ : M ≃ₘ⟮I, J⟯ N)
    {surface : Set ℂ} {measure : Measure ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {rawJet : (ℂ → E) → ℂ → E × E × E}
    {jets : W →L[ℝ] Lp (E × E × E) p measure} {parameter : W → P}
    {U core : Set W} {map : W → ℂ → M}
    (h : TubularChartRealization (I := I) surface measure p rawJet (ContinuousLinearMap.id ℝ W)
      jets parameter U core map) :
    TubularChartRealization (I := J) surface measure p rawJet (ContinuousLinearMap.id ℝ W)
      jets parameter U core (fun x z ↦ φ (map x z)) := by
  obtain ⟨v, t, r, hr, hR, hC, hS, hM, hJ⟩ := h
  refine ⟨v, φ ∘ t, r, hr, hR, hC, φ.contMDiff.comp_contMDiffOn hS, ?_, ?_⟩
  · intro x hx z
    exact ⟨(hM x hx z).1, congrArg φ (hM x hx z).2⟩
  · intro x hx z hz v₁ hv₁ v₂ hv₂ he
    exact hJ x hx z hz hv₁ hv₂ (φ.injective he)

/-- The same frame reads a vector after applying the inverse physical
differential of the target transplant. -/
def roundDiscHamiltonianTransport_frame (φ : M ≃ₘ⟮I, J⟯ N) {x : M}
    (B : TangentSpace I x ≃L[ℝ] E) : TangentSpace J (φ x) ≃L[ℝ] E :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).symm.trans B

theorem roundDiscHamiltonianTransport_frame_read (φ : M ≃ₘ⟮I, J⟯ N) {x : M}
    (B : TangentSpace I x ≃L[ℝ] E) (v : TangentSpace I x) :
    roundDiscHamiltonianTransport_frame φ B (mfderiv I J φ x v) = B v := by
  have h := DFunLike.congr_fun (φ.mfderivToContinuousLinearEquiv_coe (x := x) (by simp)) v
  rw [← h]
  change B ((φ.mfderivToContinuousLinearEquiv (by simp) x).symm
    (φ.mfderivToContinuousLinearEquiv (by simp) x v)) = B v
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The literal state variation transports by the chain rule, and its right
hand side is already in the stated inverse physical frame. -/
theorem roundDiscHamiltonianTransport_variation (φ : M ≃ₘ⟮I, J⟯ N) {f : ℝ → M}
    (B : TangentSpace I (f 0) ≃L[ℝ] E) (v : E)
    (h : HasMFDerivAt 𝓘(ℝ) I f 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (B.symm v))) :
    HasMFDerivAt 𝓘(ℝ) J (φ ∘ f) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscHamiltonianTransport_frame φ B).symm v)) := by
  have hD := ((φ.mdifferentiable (by simp)) (f 0)).hasMFDerivAt.comp 0 h
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscHamiltonianTransport_frame φ B).symm v)) =
      (mfderiv I J φ (f 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (B.symm v)) := by
    apply ContinuousLinearMap.ext
    intro t
    change t • (φ.mfderivToContinuousLinearEquiv (by simp) (f 0) (B.symm v)) =
      mfderiv I J φ (f 0) (t • B.symm v)
    rw [map_smul]
    exact congrArg (fun w : TangentSpace J (φ (f 0)) ↦ t • w)
      (DFunLike.congr_fun (φ.mfderivToContinuousLinearEquiv_coe (x := f 0) (by simp)) (B.symm v))
  rw [he]
  exact hD

end JainFirst.NativeInterface.V2
