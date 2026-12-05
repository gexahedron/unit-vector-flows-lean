module

public import JainFirst.Floer.GraphDiscEndpointTransportAmbient
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.GraphDiscEndpointTransportAmbient
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Genuine uniform transport bounds on every original graph sphere product

For any smooth diffeomorphism of the finite product, its radial ambient
extension has bounded derivative on the compact included manifold. The
same argument for its inverse supplies a single positive multiplier for
both bounds of the retained transported frame. No derivative-bound
hypothesis is imposed on the diffeomorphism, and empty products work too.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000

variable {ι : Type} [Fintype ι]

local notation "M" => (ι → UnitSphere)
local notation "A" => (ι → Vec3)
local notation "I" => sphereProductModel ι
local notation "inc" => graphDiscEndpointTransportInclusion ι

/-- Compactness bounds the derivative of an actual smooth graph ambient
diffeomorphism in the exact original native tangent model. -/
theorem exists_graphDiscEndpointTransportDerivative_bound (ψ : M ≃ₘ⟮I, I⟯ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∀ v : TangentSpace I x,
      ‖tangentSpaceCastModel I (ψ x) (mfderiv I I ψ x v)‖ ≤
        C * ‖tangentSpaceCastModel I x v‖ := by
  let Ω := graphDiscEndpointTransportAmbientOpen ι
  let R := graphDiscEndpointTransportNormalize ι
  let F : A → A := inc ∘ (ψ : M → M) ∘ R
  let K : Set A := range inc
  have hι := contMDiff_graphDiscEndpointTransportInclusion ι
  have hF : ContDiffOn ℝ ∞ F Ω := by
    exact ((hι.comp ψ.contMDiff).comp_contMDiffOn
      (contMDiffOn_graphDiscEndpointTransportNormalize ι)).contDiffOn
  have hK : IsCompact K := isCompact_range hι.continuous
  have hKΩ : K ⊆ Ω := by
    rintro y ⟨x, rfl⟩
    exact graphDiscEndpointTransportInclusion_mem ι x
  have hD := ((hF.continuousOn_fderiv_of_isOpen
    (isOpen_graphDiscEndpointTransportAmbientOpen ι) (by simp)).mono hKΩ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  let B : ℝ := max 1 C
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : F ∘ inc = inc ∘ (ψ : M → M) := by
    funext x
    exact congrArg (inc ∘ (ψ : M → M)) (graphDiscEndpointTransportNormalize_inclusion ι x)
  refine ⟨B, hB, fun x v ↦ ?_⟩
  have hx : inc x ∈ Ω := graphDiscEndpointTransportInclusion_mem ι x
  have hDiff := ((hF (inc x) hx).contDiffAt
    ((isOpen_graphDiscEndpointTransportAmbientOpen ι).mem_nhds hx)).differentiableAt (by simp)
  have hd₁ := mfderiv_comp_apply x hDiff.mdifferentiableAt
    ((hι x).mdifferentiableAt (by simp)) v
  rw [he, mfderiv_eq_fderiv] at hd₁
  have hd₂ := mfderiv_comp_apply x ((hι (ψ x)).mdifferentiableAt (by simp))
    (ψ.mdifferentiable (by simp) x) v
  have hd : fderiv ℝ F (inc x) (mvfderiv I inc x v) =
      mvfderiv I inc (ψ x) (mfderiv I I ψ x v) := hd₁.symm.trans hd₂
  rw [← norm_mvfderiv_graphDiscEndpointTransportInclusion ι (ψ x),
    ← norm_mvfderiv_graphDiscEndpointTransportInclusion ι x, ← hd]
  exact ((fderiv ℝ F (inc x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC (inc x) ⟨x, rfl⟩).trans
      (le_max_right _ _)) (norm_nonneg _))

/-- One genuine positive multiplier controls the transported frame and
its inverse for every original graph point and every supplied frame. -/
theorem exists_graphDiscEndpointTransportFrame_bounds (ψ : M ≃ₘ⟮I, I⟯ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : M)
      (b : TangentSpace I x ≃L[ℝ] (ι → EuclideanSpace ℝ (Fin 2))) (C : ℝ), 0 < C →
      (∀ w : TangentSpace I x,
        ‖b w‖ ≤ C * ‖tangentSpaceCastModel I x w‖ ∧
          ‖tangentSpaceCastModel I x w‖ ≤ C * ‖b w‖) →
      ∀ v : TangentSpace I (ψ x),
        ‖roundDiscHamiltonianTransport_frame ψ b v‖ ≤
            (C * K) * ‖tangentSpaceCastModel I (ψ x) v‖ ∧
          ‖tangentSpaceCastModel I (ψ x) v‖ ≤
            (C * K) * ‖roundDiscHamiltonianTransport_frame ψ b v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_graphDiscEndpointTransportDerivative_bound ψ
  obtain ⟨C₂, _, h₂⟩ := exists_graphDiscEndpointTransportDerivative_bound ψ.symm
  let K : ℝ := max C₁ C₂
  refine ⟨K, hC₁.trans_le (le_max_left _ _), fun x b C hC hb v ↦ ?_⟩
  let w : TangentSpace I x := (ψ.mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hd : mfderiv I I ψ x w = v := by
    rw [← ψ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v
  have hi := ψ.mfderiv_symm_apply_mfderiv_apply (by simp) x w
  rw [hd] at hi
  change ‖b w‖ ≤ (C * K) * ‖tangentSpaceCastModel I (ψ x) v‖ ∧
    ‖tangentSpaceCastModel I (ψ x) v‖ ≤ (C * K) * ‖b w‖
  have hf := h₁ x w
  rw [hd] at hf
  have hg := h₂ (ψ x) v
  change ‖tangentSpaceCastModel I x (mfderiv I I ψ.symm (ψ x) v)‖ ≤
    C₂ * ‖tangentSpaceCastModel I (ψ x) v‖ at hg
  rw [hi] at hg
  have hfw := hf.trans (mul_le_mul_of_nonneg_right
    (show C₁ ≤ K from le_max_left _ _) (norm_nonneg _))
  have hgw := hg.trans (mul_le_mul_of_nonneg_right
    (show C₂ ≤ K from le_max_right _ _) (norm_nonneg _))
  constructor
  · exact (hb w).1.trans
      ((mul_le_mul_of_nonneg_left hgw hC.le).trans_eq (mul_assoc _ _ _).symm)
  · exact hfw.trans
      ((mul_le_mul_of_nonneg_left (hb w).2 (hC₁.le.trans (le_max_left _ _))).trans_eq (by ring))

end JainFirst.NativeInterface.V2
