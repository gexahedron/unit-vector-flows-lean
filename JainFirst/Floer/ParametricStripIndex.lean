module

public import JainFirst.Floer.SplitProductIndex
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Fredholm.Stabilization

/-!
# Ordinary strip indices in a one-parameter family

An ordinary strip linearization remains an ordinary Fredholm operator when
the almost-complex structure is allowed to vary with one external real
parameter. Surjectivity of the universal linearization, together with the
nonzero translation vector, forces the ordinary index to be nonnegative.
At ordinary index zero the kernel and cokernel are both one-dimensional.

The statements below concern the actual continuous linear operators. The
attachment of an ordinary strip to these operators and the verification of
parametric transversality are separate hypotheses.
-/

@[expose] public noncomputable section

namespace JainFirst.Floer

open ContinuousLinearMap Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One real parameter raises the ordinary Fredholm index by one. -/
theorem ordinary_parameter_index (D : E →L[ℝ] F) (hD : D.IsFredholm)
    (B : ℝ →L[ℝ] F) : (D.coprod B).index = D.index + 1 := by
  have := hD.finite_ker
  have := hD.finite_coker
  simpa using D.index_coprod B

/-- Translation survives in the universal kernel. Consequently a regular
one-parameter family contains no nonstationary strip of negative ordinary
index. -/
theorem ordinary_index_nonneg_of_parametric_regular
    (D : E →L[ℝ] F) (hD : D.IsFredholm) (B : ℝ →L[ℝ] F)
    (hsurj : Function.Surjective (D.coprod B))
    (ξ : E) (hξ : ξ ≠ 0) (hker : D ξ = 0) : 0 ≤ D.index := by
  have hpair : (ξ, (0 : ℝ)) ≠ 0 := by
    intro h
    exact hξ (congrArg Prod.fst h)
  have hpairker : (D.coprod B) (ξ, 0) = 0 := by simp [hker]
  have hpos := SplitProduct.regular_index_pos (D.coprod B)
    (hD.coprod_of_finiteDimensional B) hsurj (ξ, 0) hpair hpairker
  rw [ordinary_parameter_index D hD B] at hpos
  omega

/-- At an index-zero member of a regular one-parameter family, translation
spans the ordinary kernel and precisely one obstruction remains. These are
the dimensions used in parametric gluing at a handle slide. -/
theorem ordinary_index_zero_kernel_cokernel
    (D : E →L[ℝ] F) (hD : D.IsFredholm) (B : ℝ →L[ℝ] F)
    (hsurj : Function.Surjective (D.coprod B))
    (ξ : E) (hξ : ξ ≠ 0) (hker : D ξ = 0) (hindex : D.index = 0) :
    finrank ℝ D.ker = 1 ∧ finrank ℝ (F ⧸ D.range) = 1 := by
  have := hD.finite_ker
  have := hD.finite_coker
  have hExt := hD.coprod_of_finiteDimensional B
  have := hExt.finite_ker
  have hdimExt : finrank ℝ (D.coprod B).ker = 1 := by
    have h := ordinary_parameter_index D hD B
    rw [hindex, zero_add, index_of_surjective _ hsurj] at h
    exact_mod_cast h
  have hle : finrank ℝ D.ker ≤ finrank ℝ (D.coprod B).ker :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (kerCoprodHom D B).toLinearMap) (kerCoprodHom_injective D B)
  have hne : (⟨ξ, hker⟩ : D.ker) ≠ 0 := fun h ↦ hξ (congrArg Subtype.val h)
  let : Nontrivial D.ker := nontrivial_of_ne _ _ hne
  have hpos := Module.finrank_pos (R := ℝ) (M := D.ker)
  have hdim : finrank ℝ D.ker = 1 := by omega
  refine ⟨hdim, ?_⟩
  rw [index_eq_finrank_sub, hdim] at hindex
  omega

/-- At an index-zero strip, the parameter direction removes exactly the
one-dimensional ordinary obstruction. -/
theorem ordinary_index_zero_parameter_obstruction_bijective
    (D : E →L[ℝ] F) (hD : D.IsFredholm) (B : ℝ →L[ℝ] F)
    (hsurj : Function.Surjective (D.coprod B))
    (ξ : E) (hξ : ξ ≠ 0) (hker : D ξ = 0) (hindex : D.index = 0) :
    Function.Bijective (parameterToCoker D B) := by
  have := hD.finite_coker
  have hdim := (ordinary_index_zero_kernel_cokernel D hD B hsurj ξ hξ hker hindex).2
  have hdim' : finrank ℝ ℝ = finrank ℝ (F ⧸ D.range) := by simpa using hdim.symm
  have hsurj' := (parameterToCoker_surjective_iff_coprod_surjective D B).mpr hsurj
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr hsurj',
    hsurj'⟩

end JainFirst.Floer
