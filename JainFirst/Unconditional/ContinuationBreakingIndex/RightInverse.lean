module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The supplied right inverse on its literal phase slice

The original correction data supplies a right inverse in the full completed
source whose range is exactly the phase kernel.  Its codomain restriction is
the inverse of the actual slice equivalence.  This construction preserves
the supplied map pointwise and preserves its operator norm exactly, so no
new inverse or bound is selected by downstream index arguments.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.ContinuationBreakingIndex

set_option autoImplicit false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restriction of the original derivative to the exact range of the
supplied right inverse, with that same inverse as its inverse function. -/
def sliceEquivOfRightInverse (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (Q : Y →L[ℝ] X) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hRange : Q.range = phase.ker) : phase.ker ≃L[ℝ] Y where
  toLinearMap := (D.comp phase.ker.subtypeL).toLinearMap
  invFun := fun y ↦ ⟨Q y, hRange.le ⟨y, rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    change Q (D (v : X)) = (v : X)
    obtain ⟨y, hy⟩ := hRange.symm.le v.property
    have hy' : Q y = (v : X) := hy
    have hRight : D (Q y) = y := DFunLike.congr_fun hDQ y
    rw [← hy', hRight]
  right_inv y := DFunLike.congr_fun hDQ y
  continuous_toFun := (D.comp phase.ker.subtypeL).continuous
  continuous_invFun := (Q.codRestrict phase.ker (fun y ↦ hRange.le ⟨y, rfl⟩)).continuous

/-- The forward map is the literal original derivative on the slice. -/
theorem sliceEquivOfRightInverse_apply (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (Q : Y →L[ℝ] X) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hRange : Q.range = phase.ker) (v : phase.ker) :
    sliceEquivOfRightInverse D phase Q hDQ hRange v = D (v : X) := rfl

/-- The inverse retains the supplied completed-source value exactly. -/
theorem sliceEquivOfRightInverse_symm_apply (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (Q : Y →L[ℝ] X) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hRange : Q.range = phase.ker) (y : Y) :
    ((sliceEquivOfRightInverse D phase Q hDQ hRange).symm y : X) = Q y := rfl

/-- As a continuous linear map the inverse is precisely the supplied right
inverse with its codomain restricted to its original range. -/
theorem sliceEquivOfRightInverse_symm_eq_codRestrict
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (Q : Y →L[ℝ] X)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hRange : Q.range = phase.ker) :
    (sliceEquivOfRightInverse D phase Q hDQ hRange).symm.toContinuousLinearMap =
      Q.codRestrict phase.ker (fun y ↦ hRange.le ⟨y, rfl⟩) := by
  ext y
  rfl

/-- Reinclusion of the exact slice inverse is the original supplied right
inverse as a continuous linear map on the original completed source. -/
theorem sliceEquivOfRightInverse_included_symm
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (Q : Y →L[ℝ] X)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hRange : Q.range = phase.ker) :
    phase.ker.subtypeL.comp
        (sliceEquivOfRightInverse D phase Q hDQ hRange).symm.toContinuousLinearMap = Q := by
  ext y
  rfl

/-- The phase kernel has its inherited norm, so restricting the codomain
preserves the original right-inverse bound with no loss of constant. -/
theorem norm_sliceEquivOfRightInverse_symm
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (Q : Y →L[ℝ] X)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hRange : Q.range = phase.ker) :
    ‖(sliceEquivOfRightInverse D phase Q hDQ hRange).symm.toContinuousLinearMap‖ = ‖Q‖ :=
  ContinuousLinearMap.opNorm_ext _ Q (fun _ ↦ rfl)

/-- A bound for the supplied slice inverse after inclusion into the original
source is the same bound in the inherited slice norm.  Keeping this estimate
generic avoids reconstructing the concrete Sobolev kernel norm downstream. -/
theorem norm_sliceInverse_le_of_included
    (phase : X →L[ℝ] ℝ) (S : phase.ker ≃L[ℝ] Y) {M : ℝ}
    (hM : ‖phase.ker.subtypeL.comp S.symm.toContinuousLinearMap‖ ≤ M) :
    ‖S.symm.toContinuousLinearMap‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg (phase.ker.subtypeL.comp S.symm.toContinuousLinearMap)).trans hM)
  intro y
  exact ((phase.ker.subtypeL.comp S.symm.toContinuousLinearMap).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg y))

/-- The quadratic-remainder index theorem with the original full-source
norm convention for the supplied slice inverse. -/
theorem fredholm_index_one_of_quadratic_remainder_includedInverse
    [CompleteSpace X] [CompleteSpace Y]
    (f : X → Y) (L A : X →L[ℝ] Y)
    (phase : X →L[ℝ] ℝ) (hPhase : Function.Surjective phase)
    (S : phase.ker ≃L[ℝ] Y) (hS : ∀ v : phase.ker, L v.val = S v)
    {M C ρ : ℝ}
    (hM : ‖phase.ker.subtypeL.comp S.symm.toContinuousLinearMap‖ ≤ M) (hC : 0 ≤ C)
    (hQuadratic : ∀ u ∈ Metric.closedBall (0 : X) ρ,
      ∀ v ∈ Metric.closedBall (0 : X) ρ,
      ‖(f u - f 0 - L u) - (f v - f 0 - L v)‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x : X} (hx : ‖x‖ < ρ) (hf : HasFDerivAt f A x)
    (hSmall : M * (2 * C * ‖x‖) < 1) :
    A.IsFredholm ∧ A.index = 1 :=
  fredholm_index_one_of_quadratic_remainder f L A phase hPhase S hS
    (norm_sliceInverse_le_of_included phase S hM) hC hQuadratic hx hf hSmall

/-- The original full-source right inverse itself supplies the same slice
and inverse bound in the quadratic-remainder index theorem. -/
theorem fredholm_index_one_of_quadratic_remainder_rightInverse
    [CompleteSpace X] [CompleteSpace Y]
    (f : X → Y) (L A : X →L[ℝ] Y)
    (phase : X →L[ℝ] ℝ) (hPhase : Function.Surjective phase)
    (Q : Y →L[ℝ] X) (hLQ : L.comp Q = ContinuousLinearMap.id ℝ Y)
    (hRange : Q.range = phase.ker)
    {M C ρ : ℝ} (hM : ‖Q‖ ≤ M) (hC : 0 ≤ C)
    (hQuadratic : ∀ u ∈ Metric.closedBall (0 : X) ρ,
      ∀ v ∈ Metric.closedBall (0 : X) ρ,
      ‖(f u - f 0 - L u) - (f v - f 0 - L v)‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x : X} (hx : ‖x‖ < ρ) (hf : HasFDerivAt f A x)
    (hSmall : M * (2 * C * ‖x‖) < 1) :
    A.IsFredholm ∧ A.index = 1 := by
  refine fredholm_index_one_of_quadratic_remainder f L A phase hPhase
    (sliceEquivOfRightInverse L phase Q hLQ hRange) (fun _ ↦ rfl)
    ?_ hC hQuadratic hx hf hSmall
  simpa only [norm_sliceEquivOfRightInverse_symm] using hM

end JainFirst.Unconditional.ContinuationBreakingIndex
