module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedScalarVariation
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedCurveDerivative
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame

/-! The exact indexed native state variation uses the same inverse
vertical frame as the actual indexed CR residual. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap

theorem roundTorusMovingHemisphereDiscIndexedVariation (hq : 2 < q) (a : Fin 3 → Circle)
    {x : U} (hx : x ∈ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq)
    (v : U) {ξ : ℂ → E} (hξ : ContDiffOn ℝ ∞ ξ K) (hv : (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ)
    (z : K) :
    let D : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight
      ((roundTorusMovingHemisphereDiscIndexedFrame hq a x z).symm (ξ z) : E)
    HasMFDerivAt 𝓘(ℝ) Iπ (fun s : ℝ ↦ u hq a (x + s • v) z) 0 D := by
  dsimp only
  let Y : ℝ → Fin 3 → UnitSphere := fun s ↦ u hq a (x + s • v) z
  let V : E := (roundTorusMovingHemisphereDiscIndexedFrame hq a x z).symm (ξ z)
  obtain ⟨h₀, h₁, h₂⟩ := roundTorusMovingHemisphereDiscIndexedScalarVariation hq a hx v hξ hv z
  have ht := roundTorusMovingHemisphereDiscIndexedTripleCurveDerivative
    (fun s ↦ Y s 0) (fun s ↦ Y s 1) (fun s ↦ Y s 2) (V 0) (V 1) (V 2) h₀ h₁ h₂
  have he : Y =ᶠ[𝓝 (0 : ℝ)] (fun s ↦ ![Y s 0, Y s 1, Y s 2]) := by
    apply Filter.Eventually.of_forall
    intro s
    funext j
    fin_cases j <;> rfl
  have hV : (![V 0, V 1, V 2] : E) = V := by
    funext j
    fin_cases j <;> rfl
  let B : E → (ℝ →L[ℝ] E) := (1 : ℝ →L[ℝ] ℝ).smulRight
  exact (ht.congr_mfderiv (congrArg B hV)).congr_of_eventuallyEq he

end JainFirst.NativeInterface.V2
