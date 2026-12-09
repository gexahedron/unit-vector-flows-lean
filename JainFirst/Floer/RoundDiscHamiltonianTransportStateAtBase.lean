module

public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube

/-! The inverse physical frame is read at the actual base point of the
state line, using its literal zero-time identification. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

theorem roundDiscHamiltonianTransport_variation_at_base (φ : M ≃ₘ⟮I, I⟯ M)
    {f : ℝ → M} {x : M} (hx : f 0 = x)
    (b : TangentSpace I x ≃L[ℝ] E) (v : E)
    (hf : HasMFDerivAt 𝓘(ℝ) I f 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (b.symm v))) :
    HasMFDerivAt 𝓘(ℝ) I (φ ∘ f) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscHamiltonianTransport_frame (x := x) φ b).symm v)) := by
  let frameAt (y : M) : E ≃L[ℝ] E :=
    (φ.mfderivToContinuousLinearEquiv (by simp) y).symm.trans (show TangentSpace I y ≃L[ℝ] E from b)
  have he : frameAt (f 0) = frameAt x := congrArg frameAt hx
  have h := roundDiscHamiltonianTransport_variation (f := f) φ b v hf
  change HasMFDerivAt 𝓘(ℝ) I (φ ∘ f) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((frameAt (f 0)).symm v)) at h
  change HasMFDerivAt 𝓘(ℝ) I (φ ∘ f) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((frameAt x).symm v))
  rw [← he]
  exact h

end JainFirst.NativeInterface.V2
