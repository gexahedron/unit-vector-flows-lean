module

public import JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Pairwise.TrineProductReindex

/-! Read a triple of literal physical curve derivatives in the canonical
indexed tangent model used by the lower hemisphere tube. -/

public noncomputable section

open Complex Manifold TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 70000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

theorem roundTorusMovingHemisphereDiscIndexedTripleCurveDerivative
    (c₀ c₁ c₂ : ℝ → UnitSphere) (v₀ v₁ v₂ : F)
    (h₀ : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c₀ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v₀))
    (h₁ : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c₁ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v₁))
    (h₂ : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c₂ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v₂)) :
    HasMFDerivAt 𝓘(ℝ) Iπ (fun s : ℝ ↦ ![c₀ s, c₁ s, c₂ s]) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (![v₀, v₁, v₂] : E)) := by
  let tcurve : ℝ → UnitSphere × UnitSphere × UnitSphere := fun s ↦ (c₀ s, c₁ s, c₂ s)
  let D : ℝ →L[ℝ] (F × F × F) := (1 : ℝ →L[ℝ] ℝ).smulRight (v₀, v₁, v₂)
  have hC : HasMFDerivAt 𝓘(ℝ) I₃ tcurve 0 D := by
    refine (h₀.prodMk (h₁.prodMk h₂)).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    rfl
  have hP := (JainFirst.Pairwise.TrineReindex.contMDiff_toPi.mdifferentiable (by simp) (tcurve 0)).hasMFDerivAt
  have H := hP.comp 0 hC
  refine H.congr_mfderiv (ContinuousLinearMap.ext fun s ↦ ?_)
  change ℝ at s
  change mfderiv I₃ Iπ JainFirst.Pairwise.TrineReindex.toPi (tcurve 0) (s • (v₀, v₁, v₂)) =
    s • (![v₀, v₁, v₂] : E)
  rw [JainFirst.Pairwise.TrineReindex.toPi_derivative]
  funext i
  fin_cases i <;> rfl

end JainFirst.NativeInterface.V2
