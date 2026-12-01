module

public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

/-!
# Differentials of fibrewise linear bundle maps along the zero section

Linear ingredient of the Lagrangian neighbourhood theorem (McDuff–Salamon, *Introduction to
Symplectic Topology*, 3rd ed., proof of Theorem 3.4.13): a vector bundle map over the identity,
linear on the fibres, acts on the canonical splitting `T_{0_b} = T_b B × V_b` of the tangent space
along the zero section (Tau Ceti's `Bundle.zeroSectionTangentEquiv`) as `(u, v) ↦ (u, A_b v)`.
-/

@[expose] public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ProductModel

open TauCeti TauCeti.Bundle

set_option autoImplicit false

variable {B E H F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₁ : B → Type*} [∀ b, AddCommGroup (V₁ b)] [∀ b, Module ℝ (V₁ b)]
  [∀ b, TopologicalSpace (V₁ b)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {V₂ : B → Type*} [∀ b, AddCommGroup (V₂ b)] [∀ b, Module ℝ (V₂ b)]
  [∀ b, TopologicalSpace (V₂ b)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]

/-- **The differential of a fibrewise linear bundle map along the zero section.** A map
`⟨b, v⟩ ↦ ⟨b, A_b v⟩` of vector bundles over the identity of the base, differentiable at the zero
vector over `b`, acts on the canonical splitting `T_{0_b} = T_b B × V_b` of the tangent spaces
along the zero section as `(u, v) ↦ (u, A_b v)`. -/
theorem mfderiv_zeroSection_of_fiberwise_linear
    [IsManifold I 1 B] [ContMDiffVectorBundle 1 F₁ V₁ I] [ContMDiffVectorBundle 1 F₂ V₂ I]
    (Λ : TotalSpace F₁ V₁ → TotalSpace F₂ V₂) (A : ∀ b, V₁ b →ₗ[ℝ] V₂ b)
    (hΛ : ∀ b v, Λ ⟨b, v⟩ = ⟨b, A b v⟩) (b : B)
    (hd : MDifferentiableAt (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) Λ (zeroSection F₁ V₁ b))
    (u : TangentSpace I b) (v : V₁ b) :
    mfderiv (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) Λ (zeroSection F₁ V₁ b)
        ((zeroSectionTangentEquiv (I := I) (F := F₁) (V := V₁) b).symm (u, v)) =
      (zeroSectionTangentEquiv (I := I) (F := F₂) (V := V₂) b).symm (u, A b v) := by
  rw [zeroSectionTangentEquiv_symm_eq (I := I) b u v,
    zeroSectionTangentEquiv_symm_eq (I := I) b u (A b v), map_add]
  congr 1
  · -- The map sends the zero section to the zero section.
    have hcomp : Λ ∘ zeroSection F₁ V₁ = zeroSection F₂ V₂ := by
      funext c
      simp only [Function.comp_apply, zeroSection, hΛ, map_zero]
    have h := mfderiv_comp_apply b hd (mdifferentiableAt_zeroSection ℝ _) u
    rw [hcomp] at h
    exact h.symm
  · -- The map sends the scalar line through `v` to the scalar line through `A_b v`.
    rw [zeroSectionTangentEquiv_symm_inr, zeroSectionTangentEquiv_symm_inr]
    have hl : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F₁))
        (fun t : ℝ ↦ (⟨b, t • v⟩ : TotalSpace F₁ V₁)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E), (trivializationAt F₁ V₁ b
          (⟨b, v⟩ : TotalSpace F₁ V₁)).2)) := by
      simpa only [one_smul] using TotalSpace.hasMFDerivAt_smul_curve
        (⟨b, v⟩ : TotalSpace F₁ V₁) (hasDerivAt_id' (0 : ℝ))
    have hcomp : Λ ∘ (fun t : ℝ ↦ (⟨b, t • v⟩ : TotalSpace F₁ V₁)) =
        fun t : ℝ ↦ (⟨b, t • A b v⟩ : TotalSpace F₂ V₂) := by
      funext t
      simp only [Function.comp_apply, hΛ, map_smul]
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hd hl.mdifferentiableAt
      (by simp [zeroSection]) (1 : ℝ)
    rw [hcomp] at h
    exact h.symm

end JainFirst.Unconditional.ProductModel
