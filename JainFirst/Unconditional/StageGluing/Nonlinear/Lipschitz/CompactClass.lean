module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.Center

/-!
# Compactness of the frame class and the uniform fibre Lipschitz constant (package N1b, part 2)

`frameClass Λ` is closed and bounded in a finite-dimensional space, hence compact. Its centres lie
in the open coefficient domain (`frameClass_center_mem`), so the generalized tube lemma gives one
open neighbourhood and one fibre ball inside the domain, and the compact-range Lipschitz lemma
`exists_spatialSplice_fibre_lipschitz_of_compact` gives one constant for the parametric principal
coefficient and the Hadamard factor of the parametric zeroth residual. The radius and the
constant depend only on the axes, the complex structure and `Λ`.
-/

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))

theorem isClosed_frameClass (Λ : ℝ) : IsClosed (frameClass (E := E) Λ) := by
  have hx (d : Dart E) : Continuous fun p : Jets × Dir ↦ p.1.1.2.1 d :=
    (continuous_apply d).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  have hM (d : Dart E) : Continuous fun p : Jets × Dir ↦ p.1.1.2.2 d :=
    (continuous_apply d).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  have hL (w : Fibre) (d : Dart E) : Continuous fun p : Jets × Dir ↦ p.2 w d :=
    (continuous_apply d).comp (continuous_snd.clm_apply continuous_const)
  have h₁ : IsClosed {p : Jets × Dir | ‖p.1‖ ≤ Λ} :=
    isClosed_le (continuous_norm.comp continuous_fst) continuous_const
  have h₂ : IsClosed {p : Jets × Dir | ∀ d, p.1.1.2.1 d ⬝ᵥ p.1.1.2.1 d = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d ↦ isClosed_eq ((hx d).dotProduct (hx d)) continuous_const
  have h₃ : IsClosed {p : Jets × Dir | ∀ d, (p.1.1.2.2 d)ᵀ * p.1.1.2.2 d = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d ↦
      isClosed_eq ((hM d).matrix_transpose.matrix_mul (hM d)) continuous_const
  have h₄ : IsClosed {p : Jets × Dir | ∀ (w : Fibre) (d : Dart E),
      ‖(toLp 2 (p.2 w d) : EuclideanSpace ℝ (Fin 3))‖ = ‖w d‖ ∧
        (p.1.1.2.2 d *ᵥ p.2 w d) ⬝ᵥ p.1.1.2.1 d = 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun w ↦ isClosed_iInter fun d ↦
      (isClosed_eq (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (hL w d)))
        continuous_const).inter
        (isClosed_eq (((hM d).matrix_mulVec (hL w d)).dotProduct (hx d)) continuous_const)
  exact h₁.inter (h₂.inter (h₃.inter h₄))

theorem frameClass_subset (Λ : ℝ) :
    frameClass (E := E) Λ ⊆ closedBall (0 : Jets) Λ ×ˢ closedBall (0 : Dir) 1 := by
  rintro p ⟨hΛ, -, -, hL⟩
  refine ⟨mem_closedBall_zero_iff.2 hΛ, mem_closedBall_zero_iff.2 ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun d ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i ↦ ?_
  calc ‖p.2 w d i‖ = ‖(toLp 2 (p.2 w d) : EuclideanSpace ℝ (Fin 3)) i‖ := rfl
    _ ≤ ‖(toLp 2 (p.2 w d) : EuclideanSpace ℝ (Fin 3))‖ := PiLp.norm_apply_le _ i
    _ = ‖w d‖ := (hL w d).1
    _ ≤ ‖w‖ := norm_le_pi_norm w d

theorem isCompact_frameClass (Λ : ℝ) : IsCompact (frameClass (E := E) Λ) :=
  ((isCompact_closedBall (0 : Jets) Λ).prod (isCompact_closedBall (0 : Dir) 1)).of_isClosed_subset
    (isClosed_frameClass Λ) (frameClass_subset Λ)

/-- One fibre radius and one Lipschitz constant for the two parametric coefficient maps on the
whole frame class. -/
theorem exists_frameClass_fibre_lipschitz
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (Λ : ℝ) :
    ∃ r > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ p ∈ frameClass (E := E) Λ,
      ∀ x ∈ ball (0 : Fibre) r, ∀ y ∈ ball (0 : Fibre) r,
        ‖paramPrincipal G φ a J (p, x) - paramPrincipal G φ a J (p, y)‖ ≤ K * ‖x - y‖ ∧
        ‖fiberHadamardFactor (paramZerothResidual G φ a J) (p, x) -
            fiberHadamardFactor (paramZerothResidual G φ a J) (p, y)‖ ≤ K * ‖x - y‖ := by
  let O : Set ((Jets × Dir) × Fibre) := paramPrimary ⁻¹' paramDomain G φ a
  have hO : IsOpen O :=
    (isOpen_paramDomain G φ a).preimage (contDiff_paramPrimary (E := E)).continuous
  have hK := isCompact_frameClass (E := E) Λ
  have hcenter : frameClass (E := E) Λ ×ˢ ({0} : Set Fibre) ⊆ O := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact frameClass_center_mem G φ a hp
  obtain ⟨U, W, hU, hW, hKU, h0W, hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hcenter
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  have hsub : U ×ˢ ball (0 : Fibre) r ⊆ O := fun _ hb ↦ hprod ⟨hb.1, hball hb.2⟩
  obtain ⟨C, hC, hLip⟩ := exists_spatialSplice_fibre_lipschitz_of_compact
    (paramPrincipal G φ a J) (paramZerothResidual G φ a J) hK hU hKU hr
    ((contDiffOn_paramPrincipal G φ a J).mono hsub)
    ((contDiffOn_paramZerothResidual G φ a J).mono hsub)
  exact ⟨r / 2, half_pos hr, C, hC, fun p hp x hx y hy ↦ hLip p hp x y hx hy⟩

end JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz
