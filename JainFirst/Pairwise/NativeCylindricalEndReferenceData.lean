module

public import JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Actual aligned lower/upper reference paths

The prescribed upper structures need not agree. The common lower structure is
fixed first; actual compatible paths and zero-H reference data are constructed
from these endpoints. They can be passed unchanged to the existing common-image
selector. The second part proves the exact same-flow final-frame endpoint
alignment; it does not identify different full end equations.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ J₁ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) (h₁ : σ.Compatible J₁)

/-- A collar-constant actual compatible reference family with prescribed
common lower and independently prescribed upper endpoint. -/
def nativeCylindricalEndReferenceFamily :
    ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤ :=
  .ofContMDiff
    (fun q : ℝ × M ↦ (h₀.cayleyPath h₁.tames q.1).toEndomorphism q.2)
    (h₀.contMDiff_cayleyPath h₁.tames)
    (fun q v ↦ (h₀.cayleyPath h₁.tames q.1).apply_apply q.2 v)

theorem nativeCylindricalEndReferenceFamily_apply (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    (nativeCylindricalEndReferenceFamily h₀ h₁).tangentEndomorphism (t, x) v =
      (h₀.cayleyPath h₁.tames t).toEndomorphism x v := by
  unfold nativeCylindricalEndReferenceFamily
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  exact DFunLike.congr_fun
    (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ (t, x)) v

/-- The reference Hamiltonian is explicitly zero. Selecting a common height
Hamiltonian later changes this field only, retaining the entire family. -/
def nativeCylindricalEndReferenceData : StripData σ where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := nativeCylindricalEndReferenceFamily h₀ h₁
  tame t x v hv := by
    rw [nativeCylindricalEndReferenceFamily_apply]
    exact (SmoothTwoForm.tames_iff.mp (h₀.compatible_cayleyPath h₁ t).tames) x v hv
  invariant t x v w := by
    rw [nativeCylindricalEndReferenceFamily_apply, nativeCylindricalEndReferenceFamily_apply]
    exact (SmoothTwoForm.invariant_iff.mp (h₀.compatible_cayleyPath h₁ t).invariant) x v w

@[simp] theorem nativeCylindricalEndReferenceData_hamiltonian (t : ℝ) (x : M) :
    (nativeCylindricalEndReferenceData h₀ h₁).hamiltonian (t, x) = 0 := rfl

theorem nativeCylindricalEndReferenceData_lower {t : ℝ} (ht : t ≤ 0) (x : M)
    (v : TangentSpace I x) :
    (nativeCylindricalEndReferenceData h₀ h₁).complexStructure.tangentEndomorphism (t, x) v =
      J₀.toEndomorphism x v := by
  change (h₀.cayleyPath h₁.tames t).toEndomorphism x v = _
  rw [h₀.cayleyPath_of_nonpos h₁.tames ht]

theorem nativeCylindricalEndReferenceData_upper {t : ℝ} (ht : 1 ≤ t) (x : M)
    (v : TangentSpace I x) :
    (nativeCylindricalEndReferenceData h₀ h₁).complexStructure.tangentEndomorphism (t, x) v =
      J₁.toEndomorphism x v := by
  change (h₀.cayleyPath h₁.tames t).toEndomorphism x v = _
  rw [h₀.cayleyPath_of_one_le h₁.tames ht]

theorem nativeCylindricalEndReferenceData_freeze_zero :
    (nativeCylindricalEndReferenceData h₀ h₁).complexStructure.freezeSmooth 0 = J₀ := by
  apply SmoothAlmostComplexStructure.ext
  intro x v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact ((nativeCylindricalEndReferenceData h₀ h₁).complexStructure.freeze_apply 0 x v).trans
    (nativeCylindricalEndReferenceData_lower h₀ h₁ le_rfl x v)

theorem nativeCylindricalEndReferenceData_freeze_one :
    (nativeCylindricalEndReferenceData h₀ h₁).complexStructure.freezeSmooth 1 = J₁ := by
  apply SmoothAlmostComplexStructure.ext
  intro x v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact ((nativeCylindricalEndReferenceData h₀ h₁).complexStructure.freeze_apply 1 x v).trans
    (nativeCylindricalEndReferenceData_upper h₀ h₁ le_rfl x v)

section FinalFrame

variable [BoundarylessManifold I M] [CompactSpace M] [I.Boundaryless]
  (hσ : σ.IsSymplectic) (P Q : StripData σ)

/-- Exact upper endpoint readback for the original final-frame data. -/
theorem nativeCylindricalFinalFrame_upper (x : M) (v : TangentSpace I x) :
    (chordFinalFrameData P hσ).complexStructure.tangentEndomorphism (1, x) v =
      P.complexStructure.tangentEndomorphism (1, x) v := by
  have hf : chordFlow P 1 1 = id := funext (chordFlow_self P 1)
  have he : chordFinalFrameTransport P hσ.isNondegenerate x 1 =
      ContinuousLinearEquiv.refl ℝ (TangentSpace I x) := by
    ext w
    rw [chordFinalFrameTransport_apply, hf, mfderiv_id]
    rfl
  change (chordFinalFrameFamily P hσ.isNondegenerate).tangentEndomorphism (1, x) v = _
  rw [chordFinalFrameFamily_apply]
  change (chordFinalFrameTransport P hσ.isNondegenerate x 1).symm
    (P.complexStructure.tangentEndomorphism (1, chordFlow P 1 1 x)
      (chordFinalFrameTransport P hσ.isNondegenerate x 1 v)) = _
  rw [he, hf]
  rfl

/-- Equal actual Hamiltonian flows and one shared time-zero structure give
the SAME actual transported lower structure. No target endpoint equality or
desired global cylindrical extension is assumed. -/
theorem nativeCylindricalFinalFrame_common_lower
    (hFlow : chordFlow P 1 0 = chordFlow Q 1 0)
    (hLower : ∀ x v, P.complexStructure.tangentEndomorphism (0, x) v =
      Q.complexStructure.tangentEndomorphism (0, x) v)
    (x : M) (v : TangentSpace I x) :
    (chordFinalFrameData P hσ).complexStructure.tangentEndomorphism (0, x) v =
      (chordFinalFrameData Q hσ).complexStructure.tangentEndomorphism (0, x) v := by
  have he : chordFinalFrameTransport P hσ.isNondegenerate x 0 =
      chordFinalFrameTransport Q hσ.isNondegenerate x 0 := by
    ext w
    calc
      _ = mfderiv I I (chordFlow P 1 0) x w :=
        chordFinalFrameTransport_apply P hσ.isNondegenerate x 0 w
      _ = mfderiv I I (chordFlow Q 1 0) x w :=
        congrArg (fun f : M → M ↦ (mfderiv I I f x w : E)) hFlow
      _ = _ := (chordFinalFrameTransport_apply Q hσ.isNondegenerate x 0 w).symm
  change (chordFinalFrameFamily P hσ.isNondegenerate).tangentEndomorphism (0, x) v =
    (chordFinalFrameFamily Q hσ.isNondegenerate).tangentEndomorphism (0, x) v
  rw [chordFinalFrameFamily_apply, chordFinalFrameFamily_apply]
  change (chordFinalFrameTransport P hσ.isNondegenerate x 0).symm
    (P.complexStructure.tangentEndomorphism (0, chordFlow P 1 0 x)
      (chordFinalFrameTransport P hσ.isNondegenerate x 0 v)) =
    (chordFinalFrameTransport Q hσ.isNondegenerate x 0).symm
      (Q.complexStructure.tangentEndomorphism (0, chordFlow Q 1 0 x)
        (chordFinalFrameTransport Q hσ.isNondegenerate x 0 v))
  rw [he, hFlow, hLower]

end FinalFrame

end JainFirst.Pairwise
