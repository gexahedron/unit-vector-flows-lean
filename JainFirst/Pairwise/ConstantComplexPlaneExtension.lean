module

public import JainFirst.DeterminantSquareSection
public import TauCeti.LinearAlgebra.TotallyReal.Complex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.LinearAlgebra.Prod

/-!
# A constant complex map from actual fixed-active plane factors

SOURCE-ONLY, UNCOMPILED. Complementarity of an actual full product plane
derives complementarity of its fixed first factor. Transitivity of genuine
complex real forms then gives one complex map on the fixed factors. Extend
by the identity on the common varying factor and conjugate by the actual
fixed complex coordinate split. No numerical winding, degree or index
comparison is supplied or proved here.
-/

@[expose] public noncomputable section

open Function Set TauCeti

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise

variable {F F₀ F₁ P : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]

/-- A factor of a genuine product complex real form is a complex real
form. Both disjointness and spanning are inherited from the full product. -/
theorem isComplexRealForm_fst_of_prod
    {L : Submodule ℝ F₀} {M : Submodule ℝ F₁}
    (h : IsComplexRealForm (L.prod M)) : IsComplexRealForm L := by
  apply (isMaximalTotallyReal_iff _ _).2
  have h := h.isCompl
  rw [LinearMap.lsmul_restrictScalars_prodMap, LinearMap.prodMap_map_prod] at h
  have hi :
      (L ⊓ L.map ((LinearMap.lsmul ℂ F₀ Complex.I).restrictScalars ℝ)).prod
        (M ⊓ M.map ((LinearMap.lsmul ℂ F₁ Complex.I).restrictScalars ℝ)) = ⊥ := by
    simpa only [Submodule.prod_inf_prod] using h.inf_eq_bot
  have hs :
      (L ⊔ L.map ((LinearMap.lsmul ℂ F₀ Complex.I).restrictScalars ℝ)).prod
        (M ⊔ M.map ((LinearMap.lsmul ℂ F₁ Complex.I).restrictScalars ℝ)) = ⊤ := by
    simpa only [Submodule.prod_sup_prod] using h.sup_eq_top
  have hfst : (LinearMap.fst ℝ F₀ F₁).range = ⊤ :=
    LinearMap.range_eq_top.2 fun x ↦ ⟨(x, 0), rfl⟩
  exact IsCompl.of_eq
    (by simpa only [Submodule.prod_map_fst, Submodule.map_bot] using
      congrArg (Submodule.map (LinearMap.fst ℝ F₀ F₁)) hi)
    (by simpa only [Submodule.prod_map_fst, Submodule.map_top, hfst] using
      congrArg (Submodule.map (LinearMap.fst ℝ F₀ F₁)) hs)

/-- The actual complex coordinate equivalence carries complex real forms
to complex real forms. Its complex linearity supplies the intertwining. -/
theorem isComplexRealForm_map_complexEquiv
    (e : F ≃L[ℂ] F₀) {L : Submodule ℝ F} (hL : IsComplexRealForm L) :
    IsComplexRealForm (L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ)) := by
  exact ((e.toLinearEquiv.restrictScalars ℝ).isMaximalTotallyReal_map_iff
    (by
      apply LinearMap.ext
      intro x
      exact (e.map_smul Complex.I x).symm)).2 hL

/-- If the two actual planes split as fixed active factors times the same
varying inactive factor, one fixed complex automorphism maps all the first
planes to the second ones. The inactive coordinate is literally unchanged.
The fixed factors' real-form hypotheses are derived at the supplied actual
point; they are not assumed as extra geometry. -/
theorem exists_constant_complex_map_of_fixed_factors [FiniteDimensional ℂ F]
    (e : F ≃L[ℂ] (F₀ × F₁))
    (L₀ L₁ : P → Submodule ℝ F)
    (C₀ C₁ : Submodule ℝ F₀) (B : P → Submodule ℝ F₁)
    (hL₀ : ∀ p, IsComplexRealForm (L₀ p))
    (hL₁ : ∀ p, IsComplexRealForm (L₁ p))
    (h₀ : ∀ p, (L₀ p).map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) = C₀.prod (B p))
    (h₁ : ∀ p, (L₁ p).map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) = C₁.prod (B p))
    (p₀ : P) :
    ∃ A : F ≃L[ℂ] F,
      (∀ p, (L₀ p).map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) = L₁ p) ∧
      (∀ x, (e (A x)).2 = (e x).2) := by
  have hC₀ := isComplexRealForm_map_complexEquiv e (hL₀ p₀)
  rw [h₀ p₀] at hC₀
  have hC₁ := isComplexRealForm_map_complexEquiv e (hL₁ p₀)
  rw [h₁ p₀] at hC₁
  obtain ⟨R, hR⟩ := (isComplexRealForm_fst_of_prod hC₀).exists_linearEquiv_map_eq
    (isComplexRealForm_fst_of_prod hC₁)
  let Rprod : (F₀ × F₁) ≃ₗ[ℂ] (F₀ × F₁) :=
    R.prodCongr (LinearEquiv.refl ℂ F₁)
  let Rfull : F ≃ₗ[ℂ] F :=
    e.toLinearEquiv.trans (Rprod.trans e.symm.toLinearEquiv)
  let A : F ≃L[ℂ] F := Rfull.toContinuousLinearEquiv
  have hcomm :
      (e.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
          (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        (Rprod.toLinearMap.restrictScalars ℝ).comp
          (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    apply LinearMap.ext
    intro x
    change e (e.symm (Rprod (e x))) = Rprod (e x)
    exact e.apply_symm_apply _
  have hprod (p : P) : (C₀.prod (B p)).map
      (Rprod.toLinearMap.restrictScalars ℝ) = C₁.prod (B p) := by
    have hr : Rprod.toLinearMap.restrictScalars ℝ =
        (R.toLinearMap.restrictScalars ℝ).prodMap (LinearMap.id : F₁ →ₗ[ℝ] F₁) := rfl
    rw [hr, LinearMap.prodMap_map_prod, hR, Submodule.map_id]
  refine ⟨A, ?_, ?_⟩
  · intro p
    apply Submodule.map_injective_of_injective
      (f := e.toLinearEquiv.toLinearMap.restrictScalars ℝ) e.injective
    rw [← Submodule.map_comp, hcomm, Submodule.map_comp, h₀ p, hprod p, h₁ p]
  · intro x
    change (e (e.symm (Rprod (e x)))).2 = (e x).2
    rw [e.apply_symm_apply]; rfl

end JainFirst.Pairwise
