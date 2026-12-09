module

public import TauCeti.Analysis.InnerProductSpace.RangeProjection
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# A smooth genuine left inverse of the ambient fibre derivative

Transfer the maintained Gram inverse through continuous linear
coordinates into Hilbert spaces. The derivative and the returned
inverse act in the original native model spaces.
-/

public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {E F H₁ H₂ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (e : E ≃L[ℝ] H₁) (f : F ≃L[ℝ] H₂)

private def hilbertReadOperator (L : E →L[ℝ] F) : H₁ →L[ℝ] H₂ :=
  f.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)

omit [CompleteSpace H₁] [FiniteDimensional ℝ H₁] [CompleteSpace H₂] in
private theorem contDiff_hilbertReadOperator {n : ℕ∞ω} :
    ContDiff ℝ n (hilbertReadOperator e f) :=
  contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

omit [CompleteSpace H₁] [FiniteDimensional ℝ H₁] [CompleteSpace H₂] in
private theorem hilbertReadOperator_injective_iff (L : E →L[ℝ] F) :
    Injective (hilbertReadOperator e f L) ↔ Injective L := by
  constructor
  · intro h x y hxy
    apply e.injective
    apply h
    change f (L (e.symm (e x))) = f (L (e.symm (e y)))
    simpa only [e.symm_apply_apply] using congrArg f hxy
  · intro h
    exact f.injective.comp (h.comp e.symm.injective)

/-- The Hilbert Gram inverse transported back to the original source
and target model spaces. -/
def spatialGramLeftInverse (L : E →L[ℝ] F) : F →L[ℝ] E :=
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.gramLeftInverse (hilbertReadOperator e f L)).comp f.toContinuousLinearMap)

theorem spatialGramLeftInverse_apply (L : E →L[ℝ] F) (hL : Injective L) (v : E) :
    spatialGramLeftInverse e f L (L v) = v := by
  let J := hilbertReadOperator e f L
  have hJ : Injective J := (hilbertReadOperator_injective_iff e f L).2 hL
  have hG := ContinuousLinearMap.gramLeftInverse_comp_self
    ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff J).2 hJ)
  have he : J (e v) = f (L v) := by
    change f (L (e.symm (e v))) = f (L v)
    rw [e.symm_apply_apply]
  change e.symm (ContinuousLinearMap.gramLeftInverse J (f (L v))) = v
  rw [← he]
  exact (congrArg e.symm (DFunLike.congr_fun hG (e v))).trans (e.symm_apply_apply v)

include e f in
/-- The domain on which the actual vertical ambient derivative is
injective is open. -/
theorem isOpen_spatialGramDomain :
    IsOpen {L : E →L[ℝ] F | Injective L} := by
  let g (L : E →L[ℝ] F) : H₁ →L[ℝ] H₁ :=
    (ContinuousLinearMap.adjoint (hilbertReadOperator e f L)).comp (hilbertReadOperator e f L)
  have hg := (contDiff_hilbertReadOperator (n := 0) e f).continuous
  have hcont : Continuous g :=
    (ContinuousLinearMap.adjoint.continuous.comp hg).clm_comp hg
  convert (Units.isOpen (R := H₁ →L[ℝ] H₁)).preimage hcont using 1
  ext L
  exact (hilbertReadOperator_injective_iff e f L).symm.trans
    (ContinuousLinearMap.isUnit_adjoint_comp_self_iff _).symm

/-- The transported Gram inverse is smooth on every injective operator,
with respect to the original model norms. -/
theorem contDiffOn_spatialGramLeftInverse {n : ℕ∞} :
    ContDiffOn ℝ n (spatialGramLeftInverse e f) {L : E →L[ℝ] F | Injective L} := by
  intro L hL
  have hJ := (hilbertReadOperator_injective_iff e f L).2 hL
  have hlocal := (ContinuousLinearMap.contDiffAt_gramLeftInverse
    (n := n) ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff _).2 hJ)).comp L
      (contDiff_hilbertReadOperator (n := n) e f).contDiffAt
  exact (contDiffAt_const.clm_comp (hlocal.clm_comp contDiffAt_const)).contDiffWithinAt

end JainFirst.Floer.V4
