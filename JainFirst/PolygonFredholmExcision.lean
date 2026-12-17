module

public import JainFirst.StripGluingInverse
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.FiniteRank
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Analysis.Fredholm.Stabilization

/-!
# Linear excision and finite stabilizations for punctured polygons

The results here concern actual bounded operators. A compact capping comparison transfers
Fredholmness and its index from a closed problem to both factors of the broken problem.
Finite domain parameters increase the index by their dimension. Two-sided approximate
inverses of a finite stabilization determine the index without assuming Fredholmness.

The approximate inverse is corrected by `StripGluing.exists_rightInverse_of_approx`.
The left estimate is essential: a right inverse alone does not control the kernel.
Geometric cutoff, capping and weighted norm estimates are hypotheses of applications,
not fields of an analytic data structure.
-/

public noncomputable section

open Function Module

namespace JainFirst.PolygonFredholm

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

omit [CompleteSpace F] [CompleteSpace E'] in
/-- A compact error in a bounded change of domain and target coordinates preserves
Fredholmness and index. No Fredholm assumption is made on the operator being compared. -/
theorem fredholm_index_of_compact_comparison (D : E →L[ℝ] F) (T : E' →L[ℝ] F')
    (e : E ≃L[ℝ] E') (f : F ≃L[ℝ] F') (hT : T.IsFredholm)
    (herror : IsCompactOperator
      ((f : F →L[ℝ] F').comp D - T.comp (e : E →L[ℝ] E'))) :
    D.IsFredholm ∧ D.index = T.index := by
  let K := (f : F →L[ℝ] F').comp D - T.comp (e : E →L[ℝ] E')
  have hbase := hT.comp_equiv e
  have heq : T.comp (e : E →L[ℝ] E') + K = (f : F →L[ℝ] F').comp D := by
    dsimp [K]
    abel
  have hfull := hbase.add_of_isCompactOperator herror
  rw [heq] at hfull
  refine ⟨ContinuousLinearMap.isFredholm_equiv_comp.mp hfull, ?_⟩
  have hi := ContinuousLinearMap.index_add_of_isCompactOperator hbase herror
  rw [heq] at hi
  simpa using hi

omit [CompleteSpace F] [CompleteSpace E'] in
/-- Excision cancels an auxiliary capping operator. Fredholmness of both broken factors
is a conclusion, so this also applies before Fredholmness of either factor is known. -/
theorem fredholm_index_cancel_cap {C₁ C₂ : Type*}
    [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁]
    [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [CompleteSpace C₂]
    (D : E →L[ℝ] F) (C : C₁ →L[ℝ] C₂) (T : E' →L[ℝ] F')
    (e : (E × C₁) ≃L[ℝ] E') (f : (F × C₂) ≃L[ℝ] F') (hT : T.IsFredholm)
    (herror : IsCompactOperator
      ((f : (F × C₂) →L[ℝ] F').comp (D.prodMap C) -
        T.comp (e : (E × C₁) →L[ℝ] E'))) :
    D.IsFredholm ∧ C.IsFredholm ∧ D.index = T.index - C.index := by
  obtain ⟨hprod, hi⟩ := fredholm_index_of_compact_comparison (D.prodMap C) T e f hT herror
  have hD := hprod.of_prodMap_left
  have hC := hprod.of_prodMap_right
  have := hD.finite_ker
  have := hD.finite_coker
  have := hC.finite_ker
  have := hC.finite_coker
  rw [ContinuousLinearMap.index_prodMap] at hi
  exact ⟨hD, hC, by omega⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- Moving marked points contribute their full finite dimension, even if their
derivatives have components in the range of the fixed-domain operator. -/
theorem fredholm_index_with_parameters {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (D : E →L[ℝ] F) (B : P →L[ℝ] F) (hD : D.IsFredholm) :
    (D.coprod B).IsFredholm ∧ (D.coprod B).index = D.index + finrank ℝ P := by
  have := hD.finite_ker
  have := hD.finite_coker
  exact ⟨hD.coprod_of_finiteDimensional B, ContinuousLinearMap.index_coprod D B⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- A left approximate inverse with defect less than one makes an operator injective. -/
theorem injective_of_left_approx (D : E →L[ℝ] F) (S : F →L[ℝ] E)
    (hleft : ‖S.comp D - ContinuousLinearMap.id ℝ E‖ < 1) : Injective D := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hDx : D x = 0 := hx
  have hbound := (S.comp D - ContinuousLinearMap.id ℝ E).le_opNorm x
  have hxnorm : ‖x‖ ≤ ‖S.comp D - ContinuousLinearMap.id ℝ E‖ * ‖x‖ := by
    simpa [hDx] using hbound
  have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
  simpa only [Submodule.mem_bot, norm_eq_zero] using this

omit [CompleteSpace E] in
/-- Two approximate inverse estimates give a genuine bounded inverse. The right
inverse is the GLU1 Neumann correction; the left estimate supplies injectivity. -/
theorem isInvertible_of_two_approx (D : E →L[ℝ] F) (S : F →L[ℝ] E)
    (hleft : ‖S.comp D - ContinuousLinearMap.id ℝ E‖ < 1)
    (hright : ‖D.comp S - ContinuousLinearMap.id ℝ F‖ < 1) : D.IsInvertible := by
  obtain ⟨Q, hQ, -⟩ := StripGluing.exists_rightInverse_of_approx D S hright
  have hinj := injective_of_left_approx D S hleft
  refine ⟨ContinuousLinearEquiv.equivOfInverse D Q (fun x ↦ hinj ?_)
    (fun y ↦ DFunLike.congr_fun hQ y), rfl⟩
  exact DFunLike.congr_fun hQ (D x)

section Stabilization

variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem stabilization_error_finite (B : P →L[ℝ] F)
    (q : (E × P) →L[ℝ] Q) :
    LinearMap.HasFiniteRange
      (((0 : E →L[ℝ] F).coprod B).prod q : (E × P) →L[ℝ] (F × Q)).toLinearMap := by
  have hB : LinearMap.HasFiniteRange B.toLinearMap := .of_finite_dom
  have hq : LinearMap.HasFiniteRange q.toLinearMap := .of_isNoetherian_rng
  have heq : (((0 : E →L[ℝ] F).coprod B).prod q : (E × P) →L[ℝ] (F × Q)) =
      (ContinuousLinearMap.inl ℝ F Q).comp (B.comp (ContinuousLinearMap.snd ℝ E P)) +
        (ContinuousLinearMap.inr ℝ F Q).comp q := by
    ext x <;> simp
  rw [heq, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
  exact ((hB.comp_right _).comp_left _).add (hq.comp_left _)

omit [CompleteSpace E] [CompleteSpace F] in
/-- Invertible finite stabilization computes the Fredholm index. Adjoined domain
directions have negative sign; finite kernel coordinates have positive sign. -/
theorem fredholm_index_of_stabilization (D : E →L[ℝ] F) (B : P →L[ℝ] F)
    (q : (E × P) →L[ℝ] Q) (h : ((D.coprod B).prod q).IsInvertible) :
    D.IsFredholm ∧ D.index = (finrank ℝ Q : ℤ) - finrank ℝ P := by
  let A := (D.coprod B).prod q
  let K := ((0 : E →L[ℝ] F).coprod B).prod q
  let T := D.prodMap (0 : P →L[ℝ] Q)
  have hK : LinearMap.HasFiniteRange K.toLinearMap := stabilization_error_finite B q
  have heq : A + -K = T := by
    ext x <;> simp [A, K, T]
  have hT : T.IsFredholm := by
    rw [← heq]
    exact h.isFredholm.add_hasFiniteRange hK.neg
  have hD := hT.of_prodMap_left
  have := hD.finite_ker
  have := hD.finite_coker
  have hi : T.index = 0 := by
    rw [← heq, ContinuousLinearMap.index_add_of_hasFiniteRange h.isFredholm hK.neg]
    exact ContinuousLinearMap.index_eq_zero_of_bijective A h.bijective
  dsimp [T] at hi
  rw [ContinuousLinearMap.index_prodMap, ContinuousLinearMap.index_zero] at hi
  exact ⟨hD, by omega⟩

omit [CompleteSpace E] in
/-- Quantitative two-sided splice estimates for a finite stabilization prove both
Fredholmness and its integer index, without an independent Fredholm hypothesis. -/
theorem fredholm_index_of_approx_stabilization (D : E →L[ℝ] F)
    (B : P →L[ℝ] F) (q : (E × P) →L[ℝ] Q) (S : (F × Q) →L[ℝ] (E × P))
    (hleft : ‖S.comp ((D.coprod B).prod q) - ContinuousLinearMap.id ℝ (E × P)‖ < 1)
    (hright : ‖((D.coprod B).prod q).comp S - ContinuousLinearMap.id ℝ (F × Q)‖ < 1) :
    D.IsFredholm ∧ D.index = (finrank ℝ Q : ℤ) - finrank ℝ P := by
  exact fredholm_index_of_stabilization D B q
    (isInvertible_of_two_approx _ S hleft hright)

end Stabilization

end JainFirst.PolygonFredholm
