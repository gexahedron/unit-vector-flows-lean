module

public import JainFirst.TriangleDiscRegularity
public import JainFirst.EquatorDiscRegularity
public import JainFirst.NativeInterface.Analysis
import all JainFirst.DiscRotatingLine
import all JainFirst.DiscSplit
import all JainFirst.DiscSobolev
import all JainFirst.TriangleDiscRegularity
import all JainFirst.TriangleDiscRegularityShear
import all JainFirst.EquatorDiscRegularity

/-!
# Single evaluation on the completed block disc operators

The existing hemisphere and triangle operators are Fredholm and onto. This
module proves the extra nodal condition: single boundary evaluation is onto on
their equation kernels. The witnesses are genuine weak Sobolev fields, obtained
from explicit holomorphic polynomials and the existing split/shear equivalences.

The acceptance conclusions concern these specified disc operators and their
actual continuous traces. Identifying them with the derivative of a native
nonlinear disc chart, and transporting that realization to all nine corner
fibres, remain separate geometric obligations.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Module Set TauCeti
open JainFirst.DiscSobolev
open scoped BigOperators ComplexConjugate ENNReal NNReal ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual bounded continuous boundary trace, with codomain its prescribed plane. -/
@[expose] def boundaryEvaluation (hq : 2 < q) (planes : Circle → Submodule ℝ E)
    (z : Circle) :
    boundarySubmodule hq id planes →L[ℝ] planes z :=
  (((ContinuousMap.evalCLM ℝ (circleInclusion z)).comp (representativeL hq)).comp
    (boundarySubmodule hq id planes).subtypeL).codRestrict _
      (fun u ↦ (mem_boundarySubmodule hq id planes).mp u.property z)

/-- Evaluation uses the representative at the actual marked point on the closed disc. -/
@[simp] theorem boundaryEvaluation_apply (hq : 2 < q)
    (planes : Circle → Submodule ℝ E) (z : Circle)
    (u : boundarySubmodule hq id planes) :
    (boundaryEvaluation hq planes z u).val =
      representativeL hq u.val (circleInclusion z) := rfl

end Evaluation

section Scalar

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

private theorem scalar_kernel_evaluation (n : ℕ) (z : Circle)
    (v : rotatingLine (n : ℤ) z) :
    ∃ u : RotatingW1p hq (n : ℤ), rotatingDbarL hq (n : ℤ) u = 0 ∧
      representativeL hq u.val (circleInclusion z) = v.val := by
  let f : ℂ → ℂ := fun w ↦ (v.val + w ^ n * conj v.val) / 2
  have hf : DiffContOnCl ℂ f (ball 0 1) := by
    apply Differentiable.diffContOnCl
    dsimp only [f]
    fun_prop
  have hb (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : f w = w ^ (n : ℤ) * conj (f w) := by
    have hn : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hpow : w ^ n * conj (w ^ n) = 1 := by
      rw [map_pow, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    dsimp only [f]
    simp only [map_div₀, map_add, map_mul, starRingEnd_self_apply, map_ofNat,
      zpow_natCast]
    rw [← mul_div_assoc]
    congr 1
    rw [mul_add, ← mul_assoc, hpow, one_mul, add_comm]
  let g : unitDiscCauchyRiemannKernel (n : ℤ) :=
    ⟨fun w ↦ f w, mem_unitDiscCauchyRiemannKernel_iff.mpr ⟨f, hf, hb, rfl⟩⟩
  let u := (rotatingDbarKernelEquiv hq (n : ℤ)).symm g
  refine ⟨u.val, u.property, ?_⟩
  have he := congrArg (fun h : unitDiscCauchyRiemannKernel (n : ℤ) ↦
    h.val (circleInclusion z)) ((rotatingDbarKernelEquiv hq (n : ℤ)).apply_symm_apply g)
  change representativeL hq u.val.val (circleInclusion z) = f z at he
  rw [he]
  have hv := mem_rotatingLine.mp v.property
  rw [zpow_natCast] at hv
  dsimp only [f]
  rw [← hv]
  ring

end Scalar

section Split

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
  {ι : Type} [Fintype ι]

private theorem split_kernel_evaluation (n : ι → ℕ) (z : Circle)
    (v : splitRotatingPlanes (fun i ↦ (n i : ℤ)) z) :
    ∃ u : boundarySubmodule hq id (splitRotatingPlanes (fun i ↦ (n i : ℤ))),
      splitBoundaryDbarL hq (fun i ↦ (n i : ℤ)) u = 0 ∧
        boundaryEvaluation hq (splitRotatingPlanes (fun i ↦ (n i : ℤ))) z u = v := by
  classical
  have hv (i : ι) : v.val i ∈ rotatingLine (n i : ℤ) z :=
    Submodule.mem_pi.mp v.property i (mem_univ i)
  choose w hD hev using fun i ↦ scalar_kernel_evaluation hq (n i) z ⟨v.val i, hv i⟩
  let u := (domainCoordinatesEquiv hq (fun i ↦ (n i : ℤ))).symm w
  have hu : domainCoordinatesEquiv hq (fun i ↦ (n i : ℤ)) u = w :=
    (domainCoordinatesEquiv hq (fun i ↦ (n i : ℤ))).apply_symm_apply w
  refine ⟨u, ?_, ?_⟩
  · apply lpCoordinatesEquiv.injective
    have hc := DFunLike.congr_fun (splitCoordinates_commute hq (fun i ↦ (n i : ℤ))) u
    change lpCoordinatesEquiv (splitBoundaryDbarL hq (fun i ↦ (n i : ℤ)) u) =
      lpCoordinatesEquiv 0
    rw [map_zero]
    change lpCoordinatesEquiv (splitBoundaryDbarL hq (fun i ↦ (n i : ℤ)) u) = _ at hc
    rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hu]
    exact funext hD
  · apply Subtype.ext
    funext i
    have he := congrArg (fun w : RotatingW1p hq (n i : ℤ) ↦
      representativeL hq w.val (circleInclusion z)) (congrFun hu i)
    change representativeL hq
      (postcomposeW1pL ((coord i).restrictScalars ℝ) u.val) (circleInclusion z) = _ at he
    rw [representative_postcomposeW1pL] at he
    exact he.trans (hev i)

/-- Nonnegative split disc partial indices give the exact single-evaluation acceptance.
The evaluation is onto on the equation kernel, rather than just on all sections. -/
theorem split_singleEvaluation_acceptance (n : ι → ℕ) (z : Circle) :
    NativeInterface.SingleEvaluationAcceptance
      (splitBoundaryDbarL hq (fun i ↦ (n i : ℤ)))
      (boundaryEvaluation hq (splitRotatingPlanes (fun i ↦ (n i : ℤ))) z) := by
  refine ⟨(splitBoundaryDbarL_isFredholm_index hq _).1,
    splitBoundaryDbarL_surjective hq _ (fun i ↦ by omega), ?_⟩
  exact split_kernel_evaluation hq n z

/-- U4 single-evaluation acceptance for the actual completed hemisphere model in three
spheres. Rotation and native nonlinear derivative realization are not inferred here. -/
theorem hemisphere_singleEvaluation_acceptance (i : Fin 3) (z : Circle) :
    NativeInterface.SingleEvaluationAcceptance
      (splitBoundaryDbarL hq (hemispherePartialIndex i))
      (boundaryEvaluation hq (splitRotatingPlanes (hemispherePartialIndex i)) z) := by
  have hk : (fun j : Fin 3 ↦ ((if j = i then 2 else 0 : ℕ) : ℤ)) =
      hemispherePartialIndex i := by
    funext j
    by_cases hj : j = i <;> simp [hemispherePartialIndex, hj]
  rw [← hk]
  exact split_singleEvaluation_acceptance hq (fun j : Fin 3 ↦ if j = i then 2 else 0) z

end Split

section Triangle

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- U4 single-evaluation acceptance for the actual completed minimal triangle disc
operator. The holomorphic shear transports the kernel witnesses and the marked trace. -/
theorem triangle_singleEvaluation_acceptance (z : Circle) :
    NativeInterface.SingleEvaluationAcceptance (triangleDiscDbarL hq)
      (boundaryEvaluation hq triangleTangentPlanes z) := by
  refine ⟨(triangleDiscDbarL_isFredholm_index hq).1,
    triangleDiscDbarL_surjective hq, ?_⟩
  intro v
  have hsplit : NativeInterface.SingleEvaluationAcceptance
      (splitBoundaryDbarL hq triangleTwists)
      (boundaryEvaluation hq (splitRotatingPlanes triangleTwists) z) := by
    have hk : (fun i : Fin 3 ↦ ((![0, 0, 2] : Fin 3 → ℕ) i : ℤ)) = triangleTwists := by
      funext i
      fin_cases i <;> rfl
    rw [← hk]
    exact split_singleEvaluation_acceptance hq (![0, 0, 2] : Fin 3 → ℕ) z
  let w : splitRotatingPlanes triangleTwists z :=
    ⟨triangleShear z v.val, (mem_triangleTangentPlanes_iff z v.val).mp v.property⟩
  obtain ⟨ξ, hD, he⟩ := hsplit.2.2 w
  let u := (triangleDiscDomainEquiv hq).symm ξ
  have hu : triangleDiscDomainEquiv hq u = ξ :=
    (triangleDiscDomainEquiv hq).apply_symm_apply ξ
  refine ⟨u, ?_, ?_⟩
  · apply triangleDiscCodomainEquiv.injective
    have hc := DFunLike.congr_fun (triangleDiscDbarL_conj hq) u
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hu, hD, map_zero] using hc
  · apply Subtype.ext
    apply (triangleShearEquiv z).injective
    have hr := representative_triangleDiscDomainEquiv hq u (circleInclusion z)
    rw [hu] at hr
    have he' := congrArg Subtype.val he
    exact hr.symm.trans he'

end Triangle

end JainFirst.Native.BlockG2
