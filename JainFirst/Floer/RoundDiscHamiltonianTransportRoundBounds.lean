module

public import JainFirst.Floer.RoundDiscHamiltonianTransportRoundAmbient
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all JainFirst.Floer.RoundDiscHamiltonianTransportRoundAmbient
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! Compactness gives a single genuine norm bound for the actual
diffeomorphism and its inverse in the original four-sphere tangent model.
There is no choice of or assumption about a target chart-dependent bound. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 125000

local notation "M" => (TrineProduct × UnitSphere)
local notation "A" => ((Vec3 × (Vec3 × Vec3)) × Vec3)
local notation "I" => triangleModel.prod (𝓡 2)
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "ι" => roundDiscHamiltonianRoundInclusion

/-- Uniform forward derivative bound in the literal native round tangent
model obtained from the smooth Euclidean radial extension. -/
theorem exists_roundDiscHamiltonianRoundDerivative_bound
    (φ : M ≃ₘ⟮I, I⟯ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∀ v : TangentSpace I x,
      ‖tangentSpaceCastModel I (φ x) (mfderiv I I φ x v)‖ ≤ C * ‖tangentSpaceCastModel I x v‖ := by
  let Ω := roundDiscHamiltonianRoundAmbientOpen
  let R := roundDiscHamiltonianRoundNormalize
  let F : A → A := ι ∘ (φ : M → M) ∘ R
  let K : Set A := range ι
  have hι := contMDiff_roundDiscHamiltonianRoundInclusion
  have hF : ContDiffOn ℝ ∞ F Ω := by
    exact ((hι.comp φ.contMDiff).comp_contMDiffOn contMDiffOn_roundDiscHamiltonianRoundNormalize).contDiffOn
  have hK : IsCompact K := isCompact_range hι.continuous
  have hKΩ : K ⊆ Ω := by
    rintro y ⟨x, rfl⟩
    exact roundDiscHamiltonianRoundInclusion_mem x
  have hD := ((hF.continuousOn_fderiv_of_isOpen isOpen_roundDiscHamiltonianRoundAmbientOpen
    (by simp)).mono hKΩ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  let B : ℝ := max 1 C
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : F ∘ ι = ι ∘ (φ : M → M) := by
    funext x
    exact congrArg (ι ∘ (φ : M → M)) (roundDiscHamiltonianRoundNormalize_inclusion x)
  refine ⟨B, hB, fun x v ↦ ?_⟩
  have hx : ι x ∈ Ω := roundDiscHamiltonianRoundInclusion_mem x
  have hDiff := ((hF (ι x) hx).contDiffAt (isOpen_roundDiscHamiltonianRoundAmbientOpen.mem_nhds hx)).differentiableAt
    (by simp)
  have hd₁ := mfderiv_comp_apply x hDiff.mdifferentiableAt ((hι x).mdifferentiableAt (by simp)) v
  rw [he, mfderiv_eq_fderiv] at hd₁
  have hd₂ := mfderiv_comp_apply x ((hι (φ x)).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x) v
  have hd : fderiv ℝ F (ι x) (mvfderiv I ι x v) = mvfderiv I ι (φ x) (mfderiv I I φ x v) :=
    hd₁.symm.trans hd₂
  rw [← norm_mvfderiv_roundDiscHamiltonianRoundInclusion (φ x),
    ← norm_mvfderiv_roundDiscHamiltonianRoundInclusion x, ← hd]
  exact ((fderiv ℝ F (ι x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC (ι x) ⟨x, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _))

/-- The inverse physical differential, too, has a uniform genuine bound;
these two estimates imply that the transported vertical frame and its
inverse are bounded by a single multiple of the old one. -/
theorem exists_roundDiscHamiltonianRoundTransportFrame_bounds
    (φ : M ≃ₘ⟮I, I⟯ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : M) (b : TangentSpace I x ≃L[ℝ]
      (RoundTrineAmbientModel × EuclideanSpace ℝ (Fin 2))) (C : ℝ), 0 < C →
      (∀ w : TangentSpace I x,
        ‖b w‖ ≤ C * ‖tangentSpaceCastModel I x w‖ ∧
          ‖tangentSpaceCastModel I x w‖ ≤ C * ‖b w‖) →
      ∀ v : TangentSpace I (φ x),
        ‖roundDiscHamiltonianTransport_frame φ b v‖ ≤ (C * K) * ‖tangentSpaceCastModel I (φ x) v‖ ∧
          ‖tangentSpaceCastModel I (φ x) v‖ ≤ (C * K) * ‖roundDiscHamiltonianTransport_frame φ b v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_roundDiscHamiltonianRoundDerivative_bound φ
  obtain ⟨C₂, _, h₂⟩ := exists_roundDiscHamiltonianRoundDerivative_bound φ.symm
  let K : ℝ := max C₁ C₂
  refine ⟨K, hC₁.trans_le (le_max_left _ _), fun x b C hC hb v ↦ ?_⟩
  let w : TangentSpace I x := (φ.mfderivToContinuousLinearEquiv (by simp) x).symm v
  have hd : mfderiv I I φ x w = v := by
    rw [← φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v
  have hi := φ.mfderiv_symm_apply_mfderiv_apply (by simp) x w
  rw [hd] at hi
  change ‖b w‖ ≤ (C * K) * ‖tangentSpaceCastModel I (φ x) v‖ ∧
    ‖tangentSpaceCastModel I (φ x) v‖ ≤ (C * K) * ‖b w‖
  have hf := h₁ x w
  rw [hd] at hf
  have hg := h₂ (φ x) v
  change ‖tangentSpaceCastModel I x (mfderiv I I φ.symm (φ x) v)‖ ≤
    C₂ * ‖tangentSpaceCastModel I (φ x) v‖ at hg
  rw [hi] at hg
  have hfw := hf.trans (mul_le_mul_of_nonneg_right (show C₁ ≤ K from le_max_left _ _) (norm_nonneg _))
  have hgw := hg.trans (mul_le_mul_of_nonneg_right (show C₂ ≤ K from le_max_right _ _) (norm_nonneg _))
  constructor
  · exact (hb w).1.trans ((mul_le_mul_of_nonneg_left hgw hC.le).trans_eq (mul_assoc _ _ _).symm)
  · exact hfw.trans ((mul_le_mul_of_nonneg_left (hb w).2 (hC₁.le.trans (le_max_left _ _))).trans_eq (by ring))

end JainFirst.NativeInterface.V2
