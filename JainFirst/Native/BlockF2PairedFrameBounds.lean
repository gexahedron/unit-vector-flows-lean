module

public import JainFirst.Native.BlockF2PairedBoundaryFrame
import all JainFirst.Native.BlockF2PairedBoundaryFrame
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Quantitative bounds for paired boundary frames

The finite frame construction is linear in the real basis vectors. Its
operator norm controls changes of the frame and their first derivatives.
-/

public noncomputable section

open Function Module
open scoped BigOperators

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The paired-frame change as a bounded linear map of the tuple of real vectors. -/
def stripPairedBoundaryFrameL (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) : (ι → V) →L[ℝ] (V →L[ℝ] V) :=
  let e : ι → ((ι → V) →L[ℝ] V) := fun i ↦ ContinuousLinearMap.proj i
  ∑ k, ((ContinuousLinearMap.smulRightL ℝ V V) (b.coord k).toContinuousLinearMap).comp
    (Sum.elim e (fun i ↦ J.comp (e i)) k)

@[simp]
theorem stripPairedBoundaryFrameL_apply (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (u : ι → V) :
    stripPairedBoundaryFrameL b J u = stripPairedBoundaryFrame b J u := by
  simp only [stripPairedBoundaryFrameL, stripPairedBoundaryFrame, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply]
  apply Finset.sum_congr rfl
  intro k _
  cases k <;> rfl

/-- Decay of a moving basis relative to its limiting paired basis gives the
same decay of the frame deviation from the identity in the original norm. -/
theorem norm_stripPairedBoundaryFrame_sub_id_le (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (hPair : ∀ i, J (b (Sum.inl i)) = b (Sum.inr i)) (u : ι → V) :
    ‖stripPairedBoundaryFrame b J u - ContinuousLinearMap.id ℝ V‖ ≤
      ‖stripPairedBoundaryFrameL b J‖ * ‖u - (fun i ↦ b (Sum.inl i))‖ := by
  rw [← stripPairedBoundaryFrame_self b J hPair, ← stripPairedBoundaryFrameL_apply,
    ← stripPairedBoundaryFrameL_apply, ← map_sub]
  exact (stripPairedBoundaryFrameL b J).le_opNorm _

/-- The first derivative in any source coordinates is controlled by the
derivative of the real basis vectors. -/
theorem norm_fderiv_stripPairedBoundaryFrame_le
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Basis (Sum ι ι) ℝ V) (J : V →L[ℝ] V)
    (u : X → ι → V) (z : X) (hu : DifferentiableAt ℝ u z) :
    ‖fderiv ℝ (fun x ↦ stripPairedBoundaryFrame b J (u x)) z‖ ≤
      ‖stripPairedBoundaryFrameL b J‖ * ‖fderiv ℝ u z‖ := by
  have hF := ((stripPairedBoundaryFrameL b J).hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  have hComp : (stripPairedBoundaryFrameL b J) ∘ u =
      (fun x ↦ stripPairedBoundaryFrame b J (u x)) :=
    funext fun x ↦ stripPairedBoundaryFrameL_apply b J (u x)
  rw [hComp] at hF
  rw [hF]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end JainFirst.Native.Slice.Block
