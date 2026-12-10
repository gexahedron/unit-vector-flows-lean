module

public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Fredholm.Stabilization
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-!
# The geometric parameter and negative-index exclusion

The geometric homotopy parameter belongs to the source of the derivative
whose surjectivity is selected. It is not a strip-translation quotient.
Adjoining its actual column increases the Fredholm index by one, even if
that column vanishes or is redundant. Consequently a regular relative
homotopy cannot have a zero with state index at most minus two.

The nonlinear statements use the derivatives of the literal supplied
section. Their coproduct formula is proved by differentiating its two
slices, rather than supplied as an index identity. For a relative family,
the same perturbation parameter is held fixed throughout. Fredholmness
of its original state block and regularity of its geometric derivative
remain the explicit analytic inputs.
-/

@[expose] public noncomputable section

open Function Module Set

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

set_option autoImplicit false

section Operators

variable {X G Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Adding the actual finite-dimensional geometric column preserves
Fredholmness, with no injectivity or nonzero-column requirement. -/
theorem geometricExtension_isFredholm (A : X →L[ℝ] Y) (B : G →L[ℝ] Y)
    (hA : A.IsFredholm) : (A.coprod B).IsFredholm :=
  hA.coprod_of_finiteDimensional B

/-- The index counts the whole geometric parameter source. No translation
direction is removed and no independence of the new column is assumed. -/
theorem geometricExtension_index (A : X →L[ℝ] Y) (B : G →L[ℝ] Y)
    (hA : A.IsFredholm) :
    (A.coprod B).index = A.index + (finrank ℝ G : ℤ) := by
  let : FiniteDimensional ℝ A.ker := hA.finite_ker
  let : FiniteDimensional ℝ (Y ⧸ A.range) := hA.finite_coker
  exact A.index_coprod B

/-- Surjectivity of the actual geometric extension bounds the original
state index below by minus the geometric parameter dimension. -/
theorem stateIndex_lowerBound_of_geometric_surjective
    (A : X →L[ℝ] Y) (B : G →L[ℝ] Y) (hA : A.IsFredholm)
    (hOnto : Surjective (A.coprod B)) :
    -(finrank ℝ G : ℤ) ≤ A.index := by
  have hIndex := geometricExtension_index A B hA
  have hNonnegative : 0 ≤ (A.coprod B).index := by
    rw [ContinuousLinearMap.index_of_surjective _ hOnto]
    exact Int.natCast_nonneg _
  linarith

/-- For one actual neck direction, a regular total operator has state
index at least minus one. This includes a zero neck column. -/
theorem stateIndex_ge_neg_one_of_neck_surjective
    (A : X →L[ℝ] Y) (B : ℝ →L[ℝ] Y) (hA : A.IsFredholm)
    (hOnto : Surjective (A.coprod B)) : -1 ≤ A.index := by
  simpa using stateIndex_lowerBound_of_geometric_surjective A B hA hOnto

/-- A state operator of index at most minus two cannot become onto by
adding the one geometric neck direction. -/
theorem not_surjective_neck_of_stateIndex_le_neg_two
    (A : X →L[ℝ] Y) (B : ℝ →L[ℝ] Y) (hA : A.IsFredholm)
    (hIndex : A.index ≤ -2) : ¬ Surjective (A.coprod B) := by
  intro hOnto
  have hLower := stateIndex_ge_neg_one_of_neck_surjective A B hA hOnto
  linarith

end Operators

section ActualDerivative

variable {X G Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : X × G → Y} {q : X × G}

/-- The derivative of the literal section is the coproduct of the
derivatives of its two literal slices at the same point. -/
theorem geometricDerivative_eq_coprod (hF : DifferentiableAt ℝ F q) :
    fderiv ℝ F q =
      (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).coprod
        (fderiv ℝ (fun t : G ↦ F (q.1, t)) q.2) := by
  have hState :
      fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1 =
        (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ X G) :=
    (hF.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  have hGeometric :
      fderiv ℝ (fun t : G ↦ F (q.1, t)) q.2 =
        (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ X G) :=
    (hF.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  rw [hState, hGeometric, ContinuousLinearMap.coprod_comp_inl_inr]

variable [FiniteDimensional ℝ G]

/-- Fredholmness of the original state block implies Fredholmness of the
actual state-plus-geometric derivative of the same section. -/
theorem actualGeometricDerivative_isFredholm
    (hF : DifferentiableAt ℝ F q)
    (hState : (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).IsFredholm) :
    (fderiv ℝ F q).IsFredholm := by
  rw [geometricDerivative_eq_coprod hF]
  exact geometricExtension_isFredholm _ _ hState

/-- The exact derivative increases the original state index by the
geometric dimension; the equality is derived, not assumed. -/
theorem actualGeometricDerivative_index
    (hF : DifferentiableAt ℝ F q)
    (hState : (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).IsFredholm) :
    (fderiv ℝ F q).index =
      (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).index + (finrank ℝ G : ℤ) := by
  rw [geometricDerivative_eq_coprod hF]
  exact geometricExtension_index _ _ hState

/-- A surjective actual state-plus-geometric derivative gives the
expected lower bound on the same section's state index. -/
theorem actualStateIndex_lowerBound
    (hF : DifferentiableAt ℝ F q)
    (hState : (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).IsFredholm)
    (hOnto : Surjective (fderiv ℝ F q)) :
    -(finrank ℝ G : ℤ) ≤ (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).index := by
  rw [geometricDerivative_eq_coprod hF] at hOnto
  exact stateIndex_lowerBound_of_geometric_surjective _ _ hState hOnto

end ActualDerivative

section RelativeFamily

variable {X P Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : X × (ℝ × P) → Y} {q : X × ℝ} {c : P}

/-- Fixing the original relative parameter keeps the exact state and
neck arguments of the original section. -/
theorem differentiableAt_fixedRelativeParameter
    (hF : DifferentiableAt ℝ F (q.1, (q.2, c))) :
    DifferentiableAt ℝ (fun z : X × ℝ ↦ F (z.1, (z.2, c))) q :=
  hF.comp q (differentiableAt_fst.prodMk
    (differentiableAt_snd.prodMk (differentiableAt_const c)))

/-- At the same relative parameter, the actual state-plus-neck derivative
is Fredholm whenever its original state block is Fredholm. -/
theorem relativeFamily_geometricDerivative_isFredholm
    (hF : DifferentiableAt ℝ F (q.1, (q.2, c)))
    (hState : (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).IsFredholm) :
    (fderiv ℝ (fun z : X × ℝ ↦ F (z.1, (z.2, c))) q).IsFredholm :=
  actualGeometricDerivative_isFredholm
    (differentiableAt_fixedRelativeParameter hF) hState

/-- The actual selected-family derivative has the original state index
plus one, with the original relative parameter held fixed. -/
theorem relativeFamily_geometricDerivative_index
    (hF : DifferentiableAt ℝ F (q.1, (q.2, c)))
    (hState : (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).IsFredholm) :
    (fderiv ℝ (fun z : X × ℝ ↦ F (z.1, (z.2, c))) q).index =
      (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).index + 1 := by
  simpa using actualGeometricDerivative_index
    (differentiableAt_fixedRelativeParameter hF) hState

/-- Surjectivity selected at the same relative parameter rules out state
indices below minus one at this literal section point. -/
theorem relativeFamily_stateIndex_ge_neg_one
    (hF : DifferentiableAt ℝ F (q.1, (q.2, c)))
    (hState : (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).IsFredholm)
    (hOnto : Surjective
      (fderiv ℝ (fun z : X × ℝ ↦ F (z.1, (z.2, c))) q)) :
    -1 ≤ (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).index := by
  simpa using actualStateIndex_lowerBound
    (differentiableAt_fixedRelativeParameter hF) hState hOnto

/-- In a regular fibre of the same family, the locus of native-chart
zeros whose actual state index is at most minus two is empty. The domain
may impose the original positive-neck, full-endpoint or chart conditions.
No bubble, compactness or translation-quotient premise is introduced. -/
theorem relativeFamily_negativeIndex_zeroSet_empty
    (c : P) (U : Set (X × ℝ))
    (hF : ∀ q ∈ U, F (q.1, (q.2, c)) = 0 →
      DifferentiableAt ℝ F (q.1, (q.2, c)))
    (hState : ∀ q ∈ U, F (q.1, (q.2, c)) = 0 →
      (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).IsFredholm)
    (hOnto : ∀ q ∈ U, F (q.1, (q.2, c)) = 0 →
      Surjective (fderiv ℝ (fun z : X × ℝ ↦ F (z.1, (z.2, c))) q)) :
    {q : X × ℝ | q ∈ U ∧ F (q.1, (q.2, c)) = 0 ∧
      (fderiv ℝ (fun x : X ↦ F (x, (q.2, c))) q.1).index ≤ -2} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨hq, hZero, hIndex⟩
  have hLower := relativeFamily_stateIndex_ge_neg_one
    (hF q hq hZero) (hState q hq hZero) (hOnto q hq hZero)
  linarith

end RelativeFamily

end JainFirst.Unconditional.RelativeHomotopyRegularity
