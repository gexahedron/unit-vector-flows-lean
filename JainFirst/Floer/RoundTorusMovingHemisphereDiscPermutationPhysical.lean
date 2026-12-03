module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationIntrinsic
public import JainFirst.Floer.RoundDiscHamiltonianTransportResidual
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube

/-! Read the actual transported residual, curved boundary tangent, and the
unchanged true two-sided frame bounds in the same original state space. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000

local notation "X" => (Fin 3 → UnitSphere)
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "φ" => roundTorusMovingHemisphereDiscPermutation
local notation "tr" => roundDiscHamiltonianTransport_frame

/-- The actual closed-source CR residual is unchanged in the transported
inverse frame; the target still uses the original product `J₀`. -/
theorem roundTorusMovingHemisphereDiscPermutation_residual (σ : Equiv.Perm (Fin 3))
    {u : ℂ → X} (hu : ContMDiffOn Iℂ Iπ ∞ u closedDisc) {z : ℂ} (hz : z ∈ openDisc)
    (b : TangentSpace Iπ (u z) ≃L[ℝ] E) :
    roundDiscPhysicalResidual (φ σ ∘ u) z (tr (φ σ) b) J₀ = roundDiscPhysicalResidual u z b J₀ := by
  have h := roundDiscHamiltonianTransport_cartesian (φ σ) J₀ hu hz b
  rw [← roundTorusMovingHemisphereDiscPermutation_pullback σ] at h
  exact h

private theorem mfderiv_inverse_frame_read (σ : Equiv.Perm (Fin 3)) (x : X)
    (v : TangentSpace Iπ (φ σ x)) :
    mfderiv Iπ Iπ (φ σ) x (((φ σ).mfderivToContinuousLinearEquiv (by simp) x).symm v) = v := by
  rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (φ σ) (by simp)]
  exact ((φ σ).mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v

/-- The same raw plane is read from the geometric tangent of the original
brane at the permuted physical point. -/
theorem roundTorusMovingHemisphereDiscPermutation_frame_tangent (σ : Equiv.Perm (Fin 3))
    (x : X) (b : TangentSpace Iπ x ≃L[ℝ] E) (F : Submodule ℝ E)
    (h : ∀ w, b w ∈ F ↔ (B).TangentAt x w) (v : TangentSpace Iπ (φ σ x)) :
    tr (φ σ) b v ∈ F ↔ (B).TangentAt (φ σ x) v := by
  let w := ((φ σ).mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hw : mfderiv Iπ Iπ (φ σ) x w = v := mfderiv_inverse_frame_read σ x v
  rw [← hw, roundDiscHamiltonianTransport_frame_read, roundTorusMovingHemisphereDiscPermutation_tangentAt]
  exact h w

/-- No enlarged or hypothetical target-frame bound is needed. -/
theorem roundTorusMovingHemisphereDiscPermutation_frame_bounds (σ : Equiv.Perm (Fin 3))
    (x : X) (b : TangentSpace Iπ x ≃L[ℝ] E) (C : ℝ)
    (hB : ∀ w, ‖b w‖ ≤ C * ‖tangentSpaceCastModel Iπ x w‖ ∧
      ‖tangentSpaceCastModel Iπ x w‖ ≤ C * ‖b w‖)
    (v : TangentSpace Iπ (φ σ x)) :
    ‖tr (φ σ) b v‖ ≤ C * ‖tangentSpaceCastModel Iπ (φ σ x) v‖ ∧
      ‖tangentSpaceCastModel Iπ (φ σ x) v‖ ≤ C * ‖tr (φ σ) b v‖ := by
  let w := ((φ σ).mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hw : mfderiv Iπ Iπ (φ σ) x w = v := mfderiv_inverse_frame_read σ x v
  have hn := roundTorusMovingHemisphereDiscPermutation_mfderiv_norm σ x w
  rw [hw] at hn
  change ‖b w‖ ≤ C * ‖tangentSpaceCastModel Iπ (φ σ x) v‖ ∧
    ‖tangentSpaceCastModel Iπ (φ σ x) v‖ ≤ C * ‖b w‖
  rw [hn]
  exact hB w

end JainFirst.NativeInterface.V2
