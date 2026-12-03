module

public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! Native tangent estimates for the actual prescribed target diffeomorphism
on the indexed lower three-sphere product. The smooth radial extension and
the compact ambient image give uniform bounds for both true differentials. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 130000

local notation "X" => (Fin 3 → UnitSphere)
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "A" => (Fin 3 → Vec3)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "ι" => sphereProductInclusion (Fin 3)
local notation "Ω" => (sphereProductAmbientOpen (Fin 3) : Set A)

/-- A uniform derivative estimate in the literal preferred tangent norm on
all three actual round spheres, not in an arbitrarily flattened chart. -/
theorem exists_roundTorusMovingHemisphereDiscHamiltonianDerivative_bound
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ v : TangentSpace Iπ x,
      ‖tangentSpaceCastModel Iπ (φ x) (mfderiv Iπ Iπ φ x v)‖ ≤ C * ‖tangentSpaceCastModel Iπ x v‖ := by
  let F : A → A := ι ∘ (φ : X → X) ∘ sphereProductNormalize (Fin 3)
  let K : Set A := range ι
  have hι := sphereProductInclusion_contMDiff (Fin 3)
  have hΩ : IsOpen Ω := (sphereProductAmbientOpen (Fin 3)).isOpen
  have hF : ContDiffOn ℝ ∞ F Ω := by
    exact ((hι.comp φ.contMDiff).comp_contMDiffOn
      (contMDiffOn_sphereProductNormalize (Fin 3))).contDiffOn
  have hK : IsCompact K := isCompact_range hι.continuous
  have hKΩ : K ⊆ Ω := by
    rintro y ⟨x, rfl⟩
    exact sphereProductInclusion_mem_ambientOpen (Fin 3) x
  have hD := (hF.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hKΩ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  let B : ℝ := max 1 C
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : F ∘ ι = ι ∘ (φ : X → X) := by
    funext x
    exact congrArg (ι ∘ (φ : X → X)) (sphereProductNormalize_inclusion (Fin 3) x)
  refine ⟨B, hB, fun x v ↦ ?_⟩
  have hx : ι x ∈ Ω := sphereProductInclusion_mem_ambientOpen (Fin 3) x
  have hDiff := ((hF (ι x) hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hd₁ := mfderiv_comp_apply x hDiff.mdifferentiableAt ((hι x).mdifferentiableAt (by simp)) v
  rw [he, mfderiv_eq_fderiv] at hd₁
  have hd₂ := mfderiv_comp_apply x ((hι (φ x)).mdifferentiableAt (by simp))
    (φ.mdifferentiable (by simp) x) v
  have hd : fderiv ℝ F (ι x) (mvfderiv Iπ ι x v) = mvfderiv Iπ ι (φ x) (mfderiv Iπ Iπ φ x v) :=
    hd₁.symm.trans hd₂
  rw [← norm_mvfderiv_sphereProductInclusion (Fin 3) (φ x),
    ← norm_mvfderiv_sphereProductInclusion (Fin 3) x, ← hd]
  exact ((fderiv ℝ F (ι x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC (ι x) ⟨x, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _))

/-- The same positive multiplier works for every transported physical frame
and its inverse, by applying the genuine forward bound to `φ` and `φ.symm`. -/
theorem exists_roundTorusMovingHemisphereDiscHamiltonianFrame_bounds
    (φ : X ≃ₘ⟮Iπ, Iπ⟯ X) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : X) (b : TangentSpace Iπ x ≃L[ℝ] E) (C : ℝ), 0 < C →
      (∀ w : TangentSpace Iπ x,
        ‖b w‖ ≤ C * ‖tangentSpaceCastModel Iπ x w‖ ∧
          ‖tangentSpaceCastModel Iπ x w‖ ≤ C * ‖b w‖) →
      ∀ v : TangentSpace Iπ (φ x),
        ‖roundDiscHamiltonianTransport_frame φ b v‖ ≤ (C * K) * ‖tangentSpaceCastModel Iπ (φ x) v‖ ∧
          ‖tangentSpaceCastModel Iπ (φ x) v‖ ≤ (C * K) * ‖roundDiscHamiltonianTransport_frame φ b v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_roundTorusMovingHemisphereDiscHamiltonianDerivative_bound φ
  obtain ⟨C₂, _, h₂⟩ := exists_roundTorusMovingHemisphereDiscHamiltonianDerivative_bound φ.symm
  let K : ℝ := max C₁ C₂
  refine ⟨K, hC₁.trans_le (le_max_left _ _), fun x b C hC hb v ↦ ?_⟩
  let w : TangentSpace Iπ x := (φ.mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hd : mfderiv Iπ Iπ φ x w = v := by
    rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v
  have hi := φ.mfderiv_symm_apply_mfderiv_apply (by simp) x w
  rw [hd] at hi
  change ‖b w‖ ≤ (C * K) * ‖tangentSpaceCastModel Iπ (φ x) v‖ ∧
    ‖tangentSpaceCastModel Iπ (φ x) v‖ ≤ (C * K) * ‖b w‖
  have hf := h₁ x w
  rw [hd] at hf
  have hg := h₂ (φ x) v
  change ‖tangentSpaceCastModel Iπ x (mfderiv Iπ Iπ φ.symm (φ x) v)‖ ≤
    C₂ * ‖tangentSpaceCastModel Iπ (φ x) v‖ at hg
  rw [hi] at hg
  have hfw := hf.trans (mul_le_mul_of_nonneg_right (show C₁ ≤ K from le_max_left _ _) (norm_nonneg _))
  have hgw := hg.trans (mul_le_mul_of_nonneg_right (show C₂ ≤ K from le_max_right _ _) (norm_nonneg _))
  constructor
  · exact (hb w).1.trans ((mul_le_mul_of_nonneg_left hgw hC.le).trans_eq (mul_assoc _ _ _).symm)
  · exact hfw.trans ((mul_le_mul_of_nonneg_left (hb w).2 (hC₁.le.trans (le_max_left _ _))).trans_eq (by ring))

end JainFirst.NativeInterface.V2
