module

public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.Strip
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-! Positivity and continuity of a solution's density do not require finite energy.
These versions allow finite energy to be proved for a projected solution, before
constructing its `Strip` record. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form)
  (u : C(ChordInterval × ChordInterval, M))

/-- The pointwise equation identifies the density with the tame quadratic form,
before any energy or endpoint hypotheses are imposed. -/
theorem stripDensity_eq_tame_square_of_equation (z : ℝ × ℝ)
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z.2, stripMap u z)
        (stripTimeDerivative D u z) = 0) :
    stripDensity D u z =
      form.eval₂ (stripMap u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))) := by
  have htime : stripTimeDerivative D u z =
      D.complexStructure.tangentEndomorphism (z.2, stripMap u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left heq, map_neg,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
  rw [stripDensity, htime]

/-- Nonnegativity follows directly from the actual equation and tame structure. -/
theorem stripDensity_nonneg_of_equation (z : ℝ × ℝ)
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z.2, stripMap u z)
        (stripTimeDerivative D u z) = 0) :
    0 ≤ stripDensity D u z := by
  rw [stripDensity_eq_tame_square_of_equation D u z heq]
  by_cases h : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) = 0
  · simp [h]
  · exact (D.tame _ _ _ h).le

/-- Continuity of the tame-square density needs smoothness and the equation,
but does not presume integrability. -/
theorem stripDensity_continuousOn_of_equation
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) closedStrip)
    (heq : ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) +
        D.complexStructure.tangentEndomorphism (z.2, stripMap u z)
          (stripTimeDerivative D u z) = 0) :
    ContinuousOn (stripDensity D u) openStrip := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  let f := stripMap u
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f openStrip :=
    (hsm.mono fun _ hz ↦ Ioo_subset_Icc_self hz).of_le (by simp)
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))) openStrip :=
    contMDiffOn_zero_iff.2 fun z hz ↦
      (((hf.contMDiffAt (hopen.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have htime : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 0
      (fun z : ℝ × ℝ ↦ z.2) openStrip :=
    (contDiff_snd : ContDiff ℝ 0 (fun z : ℝ × ℝ ↦ z.2)).contMDiff.contMDiffOn
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) 0
      (fun z : ℝ × ℝ ↦ (z.2, f z)) openStrip :=
    htime.prodMk (hf.of_le (by norm_num))
  have hA := (D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn hpair
  have hAv := hA.clm_bundle_apply hv
  have hform := (form.isSmoothForm.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).contMDiff
    |>.comp_contMDiffOn (hf.of_le (by norm_num))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0),
      fun z ↦ D.complexStructure.tangentEndomorphism (z.2, f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))] i)
    hform (fun i ↦ by fin_cases i <;> first | exact hv | exact hAv)
  refine (((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h))).congr fun z hz ↦ ?_
  rw [stripDensity_eq_tame_square_of_equation D u z (heq z hz),
    SmoothBundleForm.eval₂_apply]
  refine congrArg (form.val (f z)) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

end JainFirst.Floer
