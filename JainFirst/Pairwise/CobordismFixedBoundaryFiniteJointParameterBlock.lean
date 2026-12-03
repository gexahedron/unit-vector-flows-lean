module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteVariation

/-!
# Inclusion of one centre's finite fields in a common parameter space

A block inclusion has the literal original coordinates on its block
and vanishes off the block. The common finite field sum restricts
exactly to the selected smaller family along this inclusion.
-/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ}

/-- Write the smaller parameter in its indicated finite coordinates of
the common real parameter, zero in the other coordinates. -/
@[expose] def cobordismFixedBoundary_finiteJoint_parameterBlock
    (e : Fin n ↪ Fin m) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ∑ j, (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (Pi.single (e j) 1)

theorem cobordismFixedBoundary_finiteJoint_parameterBlock_apply
    (e : Fin n ↪ Fin m) (a : Fin n → ℝ) :
    cobordismFixedBoundary_finiteJoint_parameterBlock e a =
      ∑ j, a j • Pi.single (e j) (1 : ℝ) := by
  simp [cobordismFixedBoundary_finiteJoint_parameterBlock, sum_apply]

theorem cobordismFixedBoundary_finiteJoint_parameterBlock_read
    (e : Fin n ↪ Fin m) (a : Fin n → ℝ) (j : Fin n) :
    cobordismFixedBoundary_finiteJoint_parameterBlock e a (e j) = a j := by
  rw [cobordismFixedBoundary_finiteJoint_parameterBlock_apply, Finset.sum_apply]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro j' hj'
    simp [show e j ≠ e j' from fun he ↦ hj' (e.injective he).symm]

theorem cobordismFixedBoundary_finiteJoint_parameterBlock_injective (e : Fin n ↪ Fin m) :
    Injective (cobordismFixedBoundary_finiteJoint_parameterBlock e) := by
  intro a b hab
  funext j
  simpa only [cobordismFixedBoundary_finiteJoint_parameterBlock_read] using congrFun hab (e j)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]

/-- The actual smooth time-target vertical compatible variation field
type; the compatibility condition is imposed on its literal values. -/
abbrev CobordismFixedBoundaryFiniteJointField (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type :=
  Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
    fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
      verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

variable {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Restricting the common field sum to a coordinate block literally
recovers that centre's original field sum at every time-target point. -/
theorem cobordismFixedBoundary_finiteJoint_finiteDirection_parameterBlock
    (e : Fin n ↪ Fin m) (Y : Fin m → CobordismFixedBoundaryFiniteJointField I M)
    (q : ℝ × M) (a : Fin n → ℝ) :
    cobordismFixedBoundary_finiteDirection Y q
      (cobordismFixedBoundary_finiteJoint_parameterBlock e a) =
      cobordismFixedBoundary_finiteDirection (Y ∘ e) q a := by
  have hSingle (k : Fin m) : cobordismFixedBoundary_finiteDirection Y q (Pi.single k (1 : ℝ)) =
      (show E →L[ℝ] E from Y k q) := by
    rw [cobordismFixedBoundary_finiteDirection_apply, Fintype.sum_eq_single k]
    · rw [Pi.single_eq_same]
      let v : E →L[ℝ] E := Y k q
      change (1 : ℝ) • v = v
      exact one_smul ℝ v
    · intro l hl
      rw [Pi.single_eq_of_ne hl, zero_smul]
  rw [cobordismFixedBoundary_finiteJoint_parameterBlock_apply, map_sum,
    cobordismFixedBoundary_finiteDirection_apply (Y ∘ e) q a]
  simp only [map_smul, hSingle, Function.comp_apply]

end JainFirst.Pairwise
