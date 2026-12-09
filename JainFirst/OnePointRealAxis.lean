module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Compact real axis of the affine complex source

The proper real inclusion extends to the one-point compactifications.
The same real-linear inclusion appears both in the finite charts and in
reciprocal charts. Its image is the compact horizontal Lagrangian for
boundary removal of the native strip graph.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The compactified actual real axis of the complex source sphere. -/
@[expose]
def onePointRealAxis : OnePoint ℝ → OnePoint ℂ :=
  OnePoint.map ((↑) : ℝ → ℂ)

@[simp] theorem onePointRealAxis_coe (t : ℝ) :
    onePointRealAxis (t : OnePoint ℝ) = ((t : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem onePointRealAxis_infty :
    onePointRealAxis (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := rfl

private theorem onePointRealAxis_continuous : Continuous onePointRealAxis := by
  apply OnePoint.continuous_map Complex.continuous_ofReal
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact

private theorem onePointRealAxis_injective : Injective onePointRealAxis := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y => simp at h
  | coe x =>
    induction y using OnePoint.rec with
    | infty => simp at h
    | coe y => simpa only [onePointRealAxis_coe, OnePoint.coe_eq_coe, Complex.ofReal_inj] using h

private theorem onePointRealAxis_inChart (x : OnePoint ℝ) :
    (chartAt ℂ (onePointRealAxis x) : OnePoint ℂ → ℂ) ∘ onePointRealAxis ∘
      (chartAt ℝ x).symm = ((↑) : ℝ → ℂ) := by
  funext t
  induction x using OnePoint.rec with
  | coe x =>
    simp [Function.comp_def, OnePoint.chartAt_coe, OnePoint.affineChart_symm_apply,
      OnePoint.affineChart_coe]
  | infty =>
    by_cases ht : t = 0
    · subst t
      simp [Function.comp_def, OnePoint.chartAt_infty, OnePoint.invChart_symm_zero,
        OnePoint.invChart_infty]
    · simp [Function.comp_def, OnePoint.chartAt_infty, OnePoint.invChart_symm_of_ne_zero ht,
        OnePoint.invChart_coe, Complex.ofReal_inv]

/-- The compactified real inclusion is smooth in both real source charts. -/
theorem onePointRealAxis_contMDiff :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ onePointRealAxis := by
  intro x
  apply contMDiffAt_iff.2
  refine ⟨onePointRealAxis_continuous.continuousAt, ?_⟩
  have hcoe : (Complex.ofRealCLM : ℝ → ℂ) = ((↑) : ℝ → ℂ) :=
    funext Complex.ofRealCLM_apply
  have hc : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := hcoe ▸ Complex.ofRealCLM.contDiff
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, onePointRealAxis_inChart]
    using hc.contDiffWithinAt

/-- Every tangent derivative is the actual inclusion of a real coordinate. -/
theorem mfderiv_onePointRealAxis (x : OnePoint ℝ) (v : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) onePointRealAxis x v = (v : ℂ) := by
  rw [(onePointRealAxis_contMDiff.mdifferentiable (by simp) x).mfderiv_abuse]
  have hw : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) x onePointRealAxis = ((↑) : ℝ → ℂ) := by
    simpa only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp]
      using onePointRealAxis_inChart x
  simp only [hw, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact DFunLike.congr_fun (Complex.ofRealCLM.fderiv) v

/-- The compact real axis is an embedded Lagrangian for the actual sphere form. -/
theorem onePointRealAxis_lagrangian :
    OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.IsLagrangianEmbedding
      𝓘(ℝ) onePointRealAxis := by
  have he : IsEmbedding onePointRealAxis :=
    (onePointRealAxis_continuous.isClosedEmbedding onePointRealAxis_injective).isEmbedding
  have hi : IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ onePointRealAxis := by
    apply onePointRealAxis_contMDiff.isImmersion_of_injective_mfderiv (by simp)
    intro x a b hab
    rw [mfderiv_onePointRealAxis, mfderiv_onePointRealAxis] at hab
    exact Complex.ofReal_injective hab
  apply SmoothTwoForm.IsNondegenerate.IsIsotropicMap.isLagrangianEmbedding_of_finrank
    _ ⟨hi, he⟩ (by simp [Complex.finrank_real_complex])
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro x v w
  rw [mfderiv_onePointRealAxis, mfderiv_onePointRealAxis, OnePoint.eval₂_fubiniStudyForm]
  simp [← Complex.ofReal_mul]

/-- The graph of a real source point lands on the compact real axis. -/
theorem onePointRealAxis_mem_range {z : ℂ} (hz : z.im = 0) :
    (z : OnePoint ℂ) ∈ range onePointRealAxis := by
  refine ⟨(z.re : OnePoint ℝ), ?_⟩
  rw [onePointRealAxis_coe]
  congr 1
  apply Complex.ext <;> simp [hz]

end JainFirst.Floer
