module

public import JainFirst.Native.StripAnalysis.StripComplexFrameWinding
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# Fixed complex changes of the strip model

Conjugating all boundary frames by one fixed complex equivalence preserves
their relative determinant phase. The reference real form is transported at
the same time; no coordinate normalization is needed.
-/

public noncomputable section

open Function Set TauCeti
open scoped unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace X]

/-- Read a complex frame through a fixed equivalence of the model spaces. -/
abbrev complexFrameConjugate (a : V ≃L[ℂ] W) (A : V ≃L[ℂ] V) : W ≃L[ℂ] W :=
  (a.symm.trans A).trans a

/-- A fixed model change preserves continuous frame families. -/
theorem continuous_complexFrameConjugate (a : V ≃L[ℂ] W) (A : X → V ≃L[ℂ] V)
    (hA : Continuous fun x ↦ (A x : V →L[ℂ] V)) :
    Continuous fun x ↦ (complexFrameConjugate a (A x) : W →L[ℂ] W) := by
  change Continuous fun x ↦ (a : V →L[ℂ] W).comp
    ((A x : V →L[ℂ] V).comp (a.symm : W →L[ℂ] V))
  exact continuous_const.clm_comp (hA.clm_comp continuous_const)

/-- The transported reference real plane remains a complex real form. -/
theorem isComplexRealForm_map_modelEquiv (a : V ≃L[ℂ] W)
    {L : Submodule ℝ V} (hL : IsComplexRealForm L) :
    IsComplexRealForm (L.map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)) := by
  apply ((a.toLinearEquiv.restrictScalars ℝ).isMaximalTotallyReal_map_iff ?_).2 hL
  apply LinearMap.ext
  intro x
  exact (a.map_smul Complex.I x).symm

/-- Reading both a real plane and its frame through the same model map
commutes with forming the framed plane. -/
theorem complexFrameConjugate_plane (a : V ≃L[ℂ] W) (A : V ≃L[ℂ] V)
    (L : Submodule ℝ V) :
    (L.map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((complexFrameConjugate a A).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (L.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
        (a.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change a (A (a.symm (a x))) = a (A x)
  rw [a.symm_apply_apply]

/-- Complex determinants, and hence their squared phases, are unchanged
under a fixed change of model space. -/
theorem complexFrameSquaredPhase_conjugate (a : V ≃L[ℂ] W) (A : V ≃L[ℂ] V) :
    complexFrameSquaredPhase (complexFrameConjugate a A) = complexFrameSquaredPhase A := by
  have hd : LinearMap.det ((complexFrameConjugate a A).toLinearEquiv : W →ₗ[ℂ] W) =
      LinearMap.det (A.toLinearEquiv : V →ₗ[ℂ] V) := by
    change LinearMap.det ((a.toLinearEquiv : V →ₗ[ℂ] W) ∘ₗ
      (A.toLinearEquiv : V →ₗ[ℂ] V) ∘ₗ (a.symm.toLinearEquiv : W →ₗ[ℂ] V)) = _
    exact LinearMap.det_conj _ _
  apply Circle.ext
  rw [coe_complexFrameSquaredPhase, coe_complexFrameSquaredPhase, hd]

/-- The full signed relative phase is independent of the fixed complex
coordinate model used to read its two boundary-frame pairs. -/
theorem relativeComplexFramePhase_conjugate (a : V ≃L[ℂ] W)
    (A B : Bool → I → V ≃L[ℂ] V) :
    relativeComplexFramePhase (fun b t ↦ complexFrameConjugate a (A b t))
      (fun b t ↦ complexFrameConjugate a (B b t)) = relativeComplexFramePhase A B := by
  funext t
  simp only [relativeComplexFramePhase, complexFrameSquaredPhase_conjugate]

end JainFirst.Native.StripAnalysis
