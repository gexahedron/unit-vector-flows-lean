module

public import JainFirst.PolygonFredholmExcision
public import TauCeti.Analysis.Fredholm.Restriction

/-!
# Fredholm indices under finite-dimensional matching constraints

Matching is the kernel of an actual bounded evaluation or trace-difference operator.
Its codimension is the rank of that map; when the matching map is onto, it is the
dimension of the matching space. The index formula below applies before identifying
the constrained operator with a geometric glued Cauchy--Riemann operator.
Such an identification, or a compact excision comparison, is separate analytic work.
-/

public noncomputable section

open Function Module

namespace JainFirst.PolygonFredholm

variable {E F E' F' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- An onto finite-dimensional matching constraint subtracts exactly its dimension
from the index. Boundedness of the matching operator gives closedness of the constraint. -/
theorem fredholm_index_matching (T : E →L[ℝ] F) (M : E →L[ℝ] P)
    (hT : T.IsFredholm) (hM : Surjective M) :
    (T.domRestrict M.ker).IsFredholm ∧
      (T.domRestrict M.ker).index = T.index - finrank ℝ P := by
  have hfinite : LinearMap.HasFiniteRange M.toLinearMap := .of_isNoetherian_rng
  have := hfinite.cofg_ker
  have hinc := Submodule.isFredholm_subtypeL M.isClosed_ker
  have hquot : finrank ℝ (E ⧸ M.ker) = finrank ℝ P :=
    (M.toLinearMap.quotKerEquivOfSurjective hM).finrank_eq
  have hincindex : M.ker.subtypeL.index = -(finrank ℝ P : ℤ) := by
    rw [ContinuousLinearMap.index_of_injective _ Subtype.val_injective,
      Submodule.toLinearMap_subtypeL, Submodule.range_subtype, hquot]
  refine ⟨hT.domRestrict M.isClosed_ker, ?_⟩
  have hi : (T.comp M.ker.subtypeL).index = T.index + M.ker.subtypeL.index := by
    simpa only [ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_comp] using
      hT.index_comp hinc
  simpa only [ContinuousLinearMap.domRestrict, hincindex, sub_eq_add_neg] using hi

/-- Linear gluing with an onto finite matching map has the sum of the two indices,
minus the matching dimension. All matching data are bounded operators, not theorem fields. -/
theorem glued_isFredholm_index (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (M : (E × E') →L[ℝ] P) (hD : D.IsFredholm) (hD' : D'.IsFredholm)
    (hM : Surjective M) :
    ((D.prodMap D').domRestrict M.ker).IsFredholm ∧
      ((D.prodMap D').domRestrict M.ker).index = D.index + D'.index - finrank ℝ P := by
  obtain ⟨hFred, hi⟩ := fredholm_index_matching (D.prodMap D') M (hD.prodMap hD') hM
  have := hD.finite_ker
  have := hD.finite_coker
  have := hD'.finite_ker
  have := hD'.finite_coker
  exact ⟨hFred, by simpa only [ContinuousLinearMap.index_prodMap] using hi⟩

/-- The GLU1 splice identity supplies the right approximate-inverse estimate from a
commutator bound. A separate left estimate on the stabilized operator supplies kernel
control, and hence its Fredholm index. The broken inverse alone is insufficient. -/
theorem fredholm_index_of_stabilized_splice [CompleteSpace F] {Q E₀ F₀ : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (D : E →L[ℝ] F) (B : P →L[ℝ] F) (q : (E × P) →L[ℝ] Q)
    (D₀ : E₀ →L[ℝ] F₀) (Q₀ : F₀ →L[ℝ] E₀)
    (cut : (F × Q) →L[ℝ] F₀) (patch : E₀ →L[ℝ] (E × P))
    (merge : F₀ →L[ℝ] (F × Q))
    (hQ : D₀.comp Q₀ = ContinuousLinearMap.id ℝ F₀)
    (hpartition : merge.comp cut = ContinuousLinearMap.id ℝ (F × Q))
    (hleft : ‖(patch.comp (Q₀.comp cut)).comp ((D.coprod B).prod q) -
      ContinuousLinearMap.id ℝ (E × P)‖ < 1)
    (hcommutator : ‖((D.coprod B).prod q).comp patch - merge.comp D₀‖ *
      (‖Q₀‖ * ‖cut‖) < 1) :
    D.IsFredholm ∧ D.index = (finrank ℝ Q : ℤ) - finrank ℝ P := by
  refine fredholm_index_of_approx_stabilization D B q (patch.comp (Q₀.comp cut)) hleft ?_
  rw [StripGluing.splice_defect _ _ _ _ _ _ hQ hpartition]
  apply lt_of_le_of_lt _ hcommutator
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

end JainFirst.PolygonFredholm
