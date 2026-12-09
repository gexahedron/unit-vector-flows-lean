module

public import JainFirst.Native.BlockF2FibreFieldTransport
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! Exact inverses of the raw first-jet frame and the target factor,
using only invertibility near the point of the active collar. -/

public noncomputable section

open Filter Function
open scoped Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)

/-- A fibre inverse on a neighborhood is a raw first-jet inverse at its center. -/
theorem stripFibreJetField_leftInverse_of_eventually
    {A : Point → V →L[ℝ] W} {B : Point → W →L[ℝ] V} {q : Point}
    (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q)
    (hBA : ∀ᶠ z in 𝓝 q, LeftInverse (B z) (A z)) :
    LeftInverse (stripFibreJetField B q) (stripFibreJetField A q) := by
  intro v
  have hfirst : HasFDerivAt (fun z ↦ A z v.1) ((fderiv ℝ A q).flip v.1) q := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      hA.hasFDerivAt.clm_apply (hasFDerivAt_const v.1 q)
  have hconst : HasFDerivAt (fun z ↦ B z (A z v.1)) (0 : Point →L[ℝ] V) q :=
    (hasFDerivAt_const v.1 q).congr_of_eventuallyEq (hBA.mono fun z hz ↦ hz v.1)
  have heq := (hB.hasFDerivAt.clm_apply hfirst).unique hconst
  have hcancel (e : Point) :
      B q (fderiv ℝ A q e v.1) + fderiv ℝ B q e (A q v.1) = 0 := by
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,zero_apply] using
      congrArg (fun L : Point →L[ℝ] V ↦ L e) heq
  have hBA₀ : LeftInverse (B q) (A q) := mem_of_mem_nhds hBA
  simp only [stripFibreJetField_apply,map_add,add_assoc,hcancel,add_zero,
    hBA₀ v.1,hBA₀ v.2.1,hBA₀ v.2.2]

/-- The same actual inverse field undoes both three-slot jet transports on a
deep collar, including both derivatives of the frame. -/
theorem stripFibreJetField_inverse_at [CompleteSpace V]
    {A : Point → V →L[ℝ] W} {q : Point}
    (hA : DifferentiableAt ℝ A q)
    (hI : ∀ᶠ z in 𝓝 q, (A z).IsInvertible) :
    let B := fun z ↦ (A z).inverse
    LeftInverse (stripFibreJetField B q) (stripFibreJetField A q) ∧
    LeftInverse (stripFibreJetField A q) (stripFibreJetField B q) := by
  have hI₀ : (A q).IsInvertible := mem_of_mem_nhds hI
  have hB := hA.clm_inverse_of_completeSpace hI₀
  refine ⟨stripFibreJetField_leftInverse_of_eventually hA hB ?_,
    stripFibreJetField_leftInverse_of_eventually hB hA ?_⟩
  · exact hI.mono fun _ hz _ ↦ hz.inverse_apply_self _
  · exact hI.mono fun _ hz _ ↦ hz.self_apply_inverse _

/-- The target change from the polygon convention uses the complex
structure before the vertical chart frame. Its inverse is literal. -/
theorem stripChartOutputFactor_inverse
    (C : V →L[ℝ] W) (J : V →L[ℝ] V) (hC : C.IsInvertible)
    (hJ : ∀ v : V, J (J v) = -v) :
    (C.comp J).IsInvertible ∧ (C.comp J).inverse = (-J).comp C.inverse := by
  have hL : J.comp (-J) = ContinuousLinearMap.id ℝ V := by
    ext v
    change J (-(J v)) = v
    rw [map_neg,hJ,neg_neg]
  have hR : (-J).comp J = ContinuousLinearMap.id ℝ V := by
    ext v
    change -(J (J v)) = v
    rw [hJ,neg_neg]
  refine ⟨hC.comp (ContinuousLinearMap.IsInvertible.of_inverse hL hR),?_⟩
  rw [hC.inverse_comp_of_left,ContinuousLinearMap.inverse_eq hL hR]

end JainFirst.Native.StripAnalysis
