module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleIntrinsic
import all JainFirst.NativeInterface.V2.Data
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! Curved tangent transport for the actual `trineArcBrane true` through
its literal circle atlas. No linearized tangent coincidence is supplied. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "X" => (Fin 3 → UnitSphere)
local notation "C" => (Fin 3 → Circle)
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => (F × (F × F))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => triangleModel
local notation "B₀" => lowerBrane (0 : ℝ)
local notation "B₁" => trineArcBrane true
local notation "φ" => coordinateDiffeomorph
local notation "κ" => roundTorusMovingHemisphereDiscTupleCarrier
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The ranges of the actual embedding differentials correspond in exact
native tangent fibres, including the equality transports in `TangentAt`. -/
theorem roundTorusMovingHemisphereDiscTuple_tangentAt (x : X) (v : TangentSpace Iπ x) :
    (B₁).TangentAt (φ x) (mfderiv Iπ I₃ φ x v) ↔ (B₀).TangentAt x v := by
  let : ChartedSpace (Fin 3 → ℝ) (B₁).carrier := (B₁).charts
  let : ChartedSpace (ModelPi (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))) (B₀).carrier :=
    (B₀).charts
  let b₀ : C → X := lowerParam 0
  let b₁ : (B₁).carrier → TrineProduct := (B₁).embedding
  have h (a : C) : b₁ (κ a) = φ (b₀ a) := roundTorusMovingHemisphereDiscTuple_embedding a
  have he : (φ : X → TrineProduct) ∘ b₀ = b₁ ∘ κ := funext fun a ↦ (h a).symm
  have hB₀ : ContMDiff LowerModel Iπ ∞ b₀ := contMDiff_lowerParam 0
  have hB₁ : ContMDiff Iₜ I₃ ∞ b₁ := (trineArcBrane_isSmoothEmbedding true).contMDiff
  have hd (a : C) : (mfderiv Iπ I₃ φ (b₀ a)).comp (mfderiv LowerModel Iπ b₀ a) =
      (mfderiv Iₜ I₃ b₁ (κ a)).comp (mfderiv LowerModel Iₜ κ a) := by
    rw [← mfderiv_comp a ((φ).mdifferentiable (by simp) _) (hB₀.mdifferentiable (by simp) _), he,
      mfderiv_comp a (hB₁.mdifferentiable (by simp) _) ((κ).mdifferentiable (by simp) _)]
  constructor
  · rintro ⟨y, hy, _, ⟨w, hw⟩, hv⟩
    obtain ⟨a, rfl⟩ := (κ).surjective y
    have hxa : b₀ a = x := (φ).injective ((h a).symm.trans hy)
    subst x
    change TangentSpace Iₜ (κ a) at w
    let L := (κ).mfderivToContinuousLinearEquiv (by simp) a
    let w₀ := L.symm w
    have hW : mfderiv LowerModel Iₜ κ a w₀ = w :=
      (DFunLike.congr_fun ((κ).mfderivToContinuousLinearEquiv_coe (by simp) (x := a)) w₀).symm.trans
        (L.apply_symm_apply w)
    refine ⟨a, rfl, mfderiv LowerModel Iπ b₀ a w₀, ⟨w₀, rfl⟩, ?_⟩
    change mfderiv LowerModel Iπ b₀ a w₀ = v
    apply ((φ).isInvertible_mfderiv (x := b₀ a) (by simp)).injective
    have hd' := DFunLike.congr_fun (hd a) w₀
    change (mfderiv Iπ I₃ φ (b₀ a) (mfderiv LowerModel Iπ b₀ a w₀) : E₃) =
      mfderiv Iₜ I₃ b₁ (κ a) (mfderiv LowerModel Iₜ κ a w₀) at hd'
    rw [hW] at hd'
    exact hd'.trans (hw.trans hv)
  · rintro ⟨a, ha, _, ⟨w, hw⟩, hv⟩
    change b₀ a = x at ha
    subst x
    change TangentSpace LowerModel a at w
    let w₁ := mfderiv LowerModel Iₜ κ a w
    refine ⟨κ a, h a, mfderiv Iₜ I₃ b₁ (κ a) w₁, ⟨w₁, rfl⟩, ?_⟩
    have he' := DFunLike.congr_fun (hd a) w
    change (mfderiv Iπ I₃ φ (b₀ a) (mfderiv LowerModel Iπ b₀ a w) : E₃) =
      mfderiv Iₜ I₃ b₁ (κ a) w₁ at he'
    exact he'.symm.trans (congrArg (fun z ↦ mfderiv Iπ I₃ φ (b₀ a) z) (hw.trans hv))

end JainFirst.NativeInterface.V2
