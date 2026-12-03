module

public import JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorFrame

/-! Physical line variation in the exact finite Cayley fibre. -/

public noncomputable section

open Complex Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual smooth round sphere finite tube sends an affine ray to the
physical derivative given by its exact inverse differential. -/
theorem roundDiscEquatorPhysicalFibre_variation (a : Circle) (c y : V) (hc : ‖c‖ < 1 / 2) :
    HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s : ℝ ↦ roundDiscEquatorPhysicalFibre a (c + s • y)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscEquatorFrameAt a c hc).symm y)) := by
  let β := (roundDiscEquatorFrameAt a c hc).symm
  let η (s : ℝ) : V := c + s • y
  have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight y) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const y).const_add c
  have hη₀ : η 0 = c := by simp [η]
  have hbase : HasMFDerivAt 𝓘(ℝ, V) (𝓡 2) (roundDiscEquatorPhysicalFibre a) (η 0) β.toContinuousLinearMap := by
    rw [hη₀]
    exact roundDiscEquatorFrameAt_derivative a c hc
  apply (hbase.comp 0 hη.hasMFDerivAt).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro s
  change ℝ at s
  change β (s • y) = s • β y
  exact β.map_smul s y

end JainFirst.NativeInterface.V2
