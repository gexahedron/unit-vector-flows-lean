module

public import JainFirst.Native.BlockF2FibreTransport
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.BlockF2FibreTransport

/-! A fixed change of fibre norm or coordinates preserves the actual completed strip index. -/

public noncomputable section

open Function Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripFibreTransport stripFibreTargetTransport
  stripConstantPrincipal_fibreTransport)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An exact constant fibre equivalence conjugates both completed carriers and
preserves Fredholmness, invertibility, and the integer index at the same weights. -/
theorem stripConstantPrincipal_properties_of_constantFibreEquiv
    (A : V ≃L[ℝ] W) (J : V →L[ℝ] V) (J' : W →L[ℝ] W)
    (hJ : ∀ v, A (J v) = J' (A v)) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let Q := fun b s ↦ (P b s).map A.toLinearMap
    let D := stripConstantPrincipal J δ P p
    let E := stripConstantPrincipal J' δ Q p
    (D.IsFredholm ↔ E.IsFredholm) ∧ E.index = D.index ∧ (D.IsInvertible ↔ E.IsInvertible) := by
  let Q := fun b s ↦ (P b s).map A.toLinearMap
  let D := stripConstantPrincipal J δ P p
  let E := stripConstantPrincipal J' δ Q p
  have hA (b : Bool) (s : ℝ) : MapsTo A (P b s) (Q b s) := fun v hv ↦ ⟨v, hv, rfl⟩
  have hB (b : Bool) (s : ℝ) : MapsTo A.symm (Q b s) (P b s) := by
    rintro _ ⟨v, hv, rfl⟩
    change A.symm (A v) ∈ P b s
    rwa [A.symm_apply_apply]
  let e := stripFibreTransport A δ P Q hA hB p
  let t := stripFibreTargetTransport A p
  have hEq : t.toContinuousLinearMap.comp D = E.comp e.toContinuousLinearMap :=
    (stripConstantPrincipal_fibreTransport A J J' hJ δ P Q hA hB p).symm
  refine ⟨ContinuousLinearMap.isFredholm_iff_of_comp_eq (T := D) e t hEq, ?_, ?_⟩
  · calc
      E.index = (E.comp e.toContinuousLinearMap).index := (E.index_comp_equiv e).symm
      _ = (t.toContinuousLinearMap.comp D).index := congrArg ContinuousLinearMap.index hEq.symm
      _ = D.index := D.index_equiv_comp t
  · have h := congrArg ContinuousLinearMap.IsInvertible hEq
    rw [ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv] at h
    exact Iff.of_eq h

end JainFirst.Native.StripAnalysis

