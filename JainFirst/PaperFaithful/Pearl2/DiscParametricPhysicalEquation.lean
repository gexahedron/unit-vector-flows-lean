module

public import JainFirst.PaperFaithful.Pearl2.DiscParametricWeakEquation
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import all JainFirst.DiscSobolev

/-! The weak implicit section with a varying target complex structure
is the physical homogeneous Cauchy–Riemann equation on the closed disc. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

def standardComplexEndomorphism : E →L[ℝ] E :=
  I • ContinuousLinearMap.id ℝ E

/-- The actual varying principal term is half the difference of the
complex structures applied to the imaginary-direction weak derivative. -/
def discStructureCorrection (J : T × E → E →L[ℝ] E) (x : T × E) :
    (ℂ →L[ℝ] E) →L[ℝ] E :=
  (J x - standardComplexEndomorphism).comp ((1 / 2 : ℝ) • ContinuousLinearMap.apply ℝ E I)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem discStructureCorrection_contDiff (J : T × E → E →L[ℝ] E) (hJ : ContDiff ℝ 1 J) :
    ContDiff ℝ 1 (discStructureCorrection J) := by
  have hder : ContDiff ℝ 1 (fun _ : T × E ↦ (1 / 2 : ℝ) • ContinuousLinearMap.apply ℝ E I) :=
    contDiff_const
  exact (hJ.sub contDiff_const).clm_comp hder

omit [NormedSpace ℝ T] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem discStructureCorrection_zero (J : T × E → E →L[ℝ] E)
    (hJ : ∀ x, J (0, x) = standardComplexEndomorphism) (x : E) :
    discStructureCorrection J (0, x) = 0 := by
  simp only [discStructureCorrection, hJ, sub_self, ContinuousLinearMap.zero_comp]

omit [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem dbar_add_structureCorrection
    (J : T × E → E →L[ℝ] E) (x : T × E) (D : ℂ →L[ℝ] E) :
    conjWirtingerPartL D + discStructureCorrection J x D = (1 / 2 : ℝ) • (D 1 + J x (D I)) := by
  have htwo : (2 : ℂ)⁻¹ = (((1 / 2 : ℝ)) : ℂ) := by norm_num
  have hr (v : E) : (((1 / 2 : ℝ)) : ℂ) • v = (1 / 2 : ℝ) • v :=
    algebraMap_smul ℂ (1 / 2 : ℝ) v
  simp only [conjWirtingerPartL, discStructureCorrection, standardComplexEndomorphism, htwo,
    smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply,
    hr, map_smul, ← smul_add]
  congr 1
  abel

/-- Every zero of the actual variable-structure operator has its exact
continuous representative in the physical closed-disc weak equation. -/
theorem exists_weakClosedDisc_of_parametricCR_zero (hp : 2 < p) (t : T)
    (u : DiscW1p E p) (J : T × E → E →L[ℝ] E)
    (hJ : ContDiff ℝ 1 J)
    (hzero : parametricDiscDbar hp (discStructureCorrection J)
      (discStructureCorrection_contDiff J hJ).continuous (t, u) = 0) :
    ∃ f : ℂ → E, (∀ z : closedBall (0 : ℂ) 1, representativeL hp u z = f z) ∧
      IsWeakCauchyRiemannOn p (closedBall (0 : ℂ) 1)
        (fun _ x ↦ J (t, x)) (fun _ _ ↦ 0) f := by
  obtain ⟨f, hf, hval, hrep⟩ := exists_continuousOn_representative hp u
  have hbounding : Opens.interior (closedBall (0 : ℂ) 1) = disc := by
    apply Opens.ext
    simp [interior_closedBall, one_ne_zero]
  have hmem : MemLpLoc p (closedBall (0 : ℂ) 1) (derivativeL u) := by
    apply memLpLoc_iff.2
    intro K hK _
    have hd : MemLp (derivativeL u) p (volume.restrict (closedBall (0 : ℂ) 1)) := by
      rw [volume.restrict_closedBall_eq_restrict_ball (0 : ℂ) 1]
      exact Lp.memLp _
    exact hd.mono_measure (Measure.restrict_mono hK le_rfl)
  refine ⟨f, hrep, isWeakCauchyRiemannOn_iff.2 ⟨hf, hf.memLpLoc, derivativeL u, ?_, hmem, ?_⟩⟩
  · rw [hbounding]
    exact (hasWeakFDerivOn u).congr_ae hval
  · change ∀ᵐ z ∂volume.restrict (Opens.interior (closedBall (0 : ℂ) 1) : Set ℂ),
      derivativeL u z 1 + J (t, f z) (derivativeL u z I) = 0
    rw [hbounding]
    have heq := parametricDiscDbar_ae hp (discStructureCorrection J)
      (discStructureCorrection_contDiff J hJ).continuous (t, u)
    rw [hzero] at heq
    filter_upwards [heq, hval, Lp.coeFn_zero E p discMeasure] with z hz hv h0
    rw [h0, hv, dbar_add_structureCorrection] at hz
    exact ((smul_eq_zero.1 hz.symm).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0))

end JainFirst.DiscSobolev
