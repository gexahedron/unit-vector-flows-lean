module

public import JainFirst.Native.BlockG2Evaluation
public import JainFirst.Native.GluingNodalMatching
public import TauCeti.Analysis.Fredholm.Restriction
import all JainFirst.DiscRotatingLine
import all JainFirst.DiscSobolev
import all JainFirst.DiscRotatingFredholm
import all JainFirst.Native.BlockG2Evaluation
import all JainFirst.NativeInterface.Analysis
import all JainFirst.EquatorDiscRegularity
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all Mathlib.Basic.Real.Basic
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import all TauCeti.Analysis.Sobolev.GraphStep.Basic
import all Mathlib.Analysis.Normed.Lp.WithLp
import all Mathlib.Analysis.Normed.Lp.ProdLp
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Group.Quotient
import all Mathlib.Analysis.Normed.Module.Basic
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Complex.Norm

/-!
# The two marked-disc source directions in the rotating hemisphere frame

For the standard hemisphere the holomorphic frame is multiplication by `-i`.
The two actual source vector fields fixing the boundary mark `1`, namely
`1 - w²` and `i(1 - w)²`, therefore become `-i(1 - w²)` and `(1 - w)²`.
They are actual weak Sobolev kernel elements, vanish at that mark, and have
an explicit bounded two-dimensional slice read from their value at the centre.

This supplies the source slice in the specified rotating model. Transport to a
native disc's raw jet completion and the constant-strip smoothing remain open.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Module Set TauCeti
open JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 100000

private theorem twoSlice_singleEvaluation {E F P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : E →L[ℝ] F) (ev : E →L[ℝ] P) (slice : E →L[ℝ] ℝ × ℝ)
    (hD : D.IsFredholm) (hs : Surjective slice) (honto : Surjective D)
    (hev : ∀ v, ∃ x, D x = 0 ∧ ev x = v)
    (hrecover : ∀ x, ∃ y : slice.ker, D y.val = D x ∧ ev y.val = ev x) :
    NativeInterface.SingleEvaluationAcceptance (D.comp slice.ker.subtypeL)
      (ev.comp slice.ker.subtypeL) := by
  have : FiniteDimensional ℝ (E ⧸ slice.ker) :=
    (slice.toLinearMap.quotKerEquivOfSurjective hs).symm.finiteDimensional
  have hinc := slice.ker.isFredholm_subtypeL slice.isClosed_ker
  refine ⟨hD.comp hinc, ?_, ?_⟩
  · intro f
    obtain ⟨x, hx⟩ := honto f
    obtain ⟨y, hy, _⟩ := hrecover x
    exact ⟨y, hy.trans hx⟩
  · intro v
    obtain ⟨x, hx, he⟩ := hev v
    obtain ⟨y, hy, hye⟩ := hrecover x
    exact ⟨y, hy.trans hx, hye.trans he⟩

private theorem twoSlice_index {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) (slice : E →L[ℝ] ℝ × ℝ)
    (hD : D.IsFredholm) (hs : Surjective slice) :
    ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := F)
      (D.comp slice.ker.subtypeL) = D.index - 2 := by
  have : FiniteDimensional ℝ (E ⧸ slice.ker) :=
    (slice.toLinearMap.quotKerEquivOfSurjective hs).symm.finiteDimensional
  have hcodim : finrank ℝ (E ⧸ slice.ker) = 2 := by
    calc
      _ = finrank ℝ (ℝ × ℝ) :=
        (slice.toLinearMap.quotKerEquivOfSurjective hs).finrank_eq
      _ = 2 := by simp
  have hinc := slice.ker.isFredholm_subtypeL slice.isClosed_ker
  have hi := hD.index_comp hinc
  change ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := F)
      (D.comp slice.ker.subtypeL) = D.index +
    ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := E) slice.ker.subtypeL at hi
  have hi' : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := E)
      slice.ker.subtypeL = -2 := by
    rw [ContinuousLinearMap.index_of_injective (𝕜 := ℝ) (E := slice.ker) (F := E)
      slice.ker.subtypeL Subtype.val_injective,
      Submodule.toLinearMap_subtypeL, Submodule.range_subtype, hcodim]
    norm_num
  simpa only [hi', sub_eq_add_neg] using hi

private theorem singleEvaluation_fixed_bijective {E F P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (D : E →L[ℝ] F) (ev : E →L[ℝ] P)
    (haccept : NativeInterface.SingleEvaluationAcceptance D ev)
    (hindex : D.index = finrank ℝ P) : Bijective (D.domRestrict ev.ker) := by
  obtain ⟨hF, hS, hev⟩ := haccept
  apply Gluing.fixedEvaluation_bijective D ev hF hS _ hindex
  intro v
  obtain ⟨x, hx, he⟩ := hev v
  exact ⟨⟨x, hx⟩, he⟩


/-- The actual two source directions fixing `1`, in the standard hemisphere frame. -/
@[expose] def markedOrbitPolynomial (j : Fin 2) (w : ℂ) : ℂ :=
  ![-Complex.I * (1 - w ^ 2), (1 - w) ^ 2] j

private theorem markedOrbit_boundary (j : Fin 2) (w : ℂ)
    (hw : w ∈ sphere (0 : ℂ) 1) :
    markedOrbitPolynomial j w = w ^ (2 : ℤ) * conj (markedOrbitPolynomial j w) := by
  have hn : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
  have hc : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have hc₂ : w ^ 2 * (conj w) ^ 2 = 1 := by rw [← mul_pow, hc]; norm_num
  fin_cases j
  · change -Complex.I * (1 - w ^ 2) =
      w ^ (2 : ℤ) * conj (-Complex.I * (1 - w ^ 2))
    simp only [zpow_ofNat, map_mul,
      map_neg, Complex.conj_I, map_sub, map_one, map_pow]
    linear_combination Complex.I * hc₂
  · change (1 - w) ^ 2 = w ^ (2 : ℤ) * conj ((1 - w) ^ 2)
    simp only [zpow_ofNat, map_pow, map_sub, map_one]
    calc
      (1 - w) ^ 2 = (w - 1) ^ 2 := by ring
      _ = (w * (1 - conj w)) ^ 2 := by rw [mul_sub, mul_one, hc]
      _ = w ^ 2 * (1 - conj w) ^ 2 := mul_pow _ _ _

private theorem markedOrbit_holomorphic (j : Fin 2) :
    Differentiable ℂ (markedOrbitPolynomial j) := by
  fin_cases j
  · change Differentiable ℂ (fun w : ℂ ↦ -Complex.I * (1 - w ^ 2))
    fun_prop
  · change Differentiable ℂ (fun w : ℂ ↦ (1 - w) ^ 2)
    fun_prop

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

private def markedOrbitKernel (j : Fin 2) :
    (rotatingDbarL hq 2).ker :=
  (rotatingDbarKernelEquiv hq 2).symm
    ⟨fun w ↦ markedOrbitPolynomial j w,
      mem_unitDiscCauchyRiemannKernel_iff.mpr
        ⟨markedOrbitPolynomial j, (markedOrbit_holomorphic j).diffContOnCl,
          markedOrbit_boundary j, rfl⟩⟩

/-- The source directions as actual elements of the completed rotating disc domain. -/
def markedOrbit (j : Fin 2) : RotatingW1p hq 2 :=
  (markedOrbitKernel hq j).val

/-- The representative is the displayed source vector field on the entire closed disc. -/
theorem representative_markedOrbit (j : Fin 2) (w : closedBall (0 : ℂ) 1) :
    representativeL hq (markedOrbit hq j).val w = markedOrbitPolynomial j w := by
  have h := congrArg (fun f : unitDiscCauchyRiemannKernel 2 ↦ f.val w)
    ((rotatingDbarKernelEquiv hq 2).apply_symm_apply
      ⟨fun w ↦ markedOrbitPolynomial j w,
        mem_unitDiscCauchyRiemannKernel_iff.mpr
          ⟨markedOrbitPolynomial j, (markedOrbit_holomorphic j).diffContOnCl,
            markedOrbit_boundary j, rfl⟩⟩)
  exact h

/-- Both actual source directions lie in the equation kernel. -/
@[simp] theorem rotatingDbarL_markedOrbit (j : Fin 2) :
    rotatingDbarL hq 2 (markedOrbit hq j) = 0 :=
  (markedOrbitKernel hq j).property

/-- Both directions fix the actual boundary evaluation at `1`. -/
@[simp] theorem boundaryEvaluation_markedOrbit (j : Fin 2) :
    boundaryEvaluation hq (rotatingLine 2) 1 (markedOrbit hq j) = 0 := by
  apply Subtype.ext
  rw [boundaryEvaluation_apply, representative_markedOrbit]
  fin_cases j <;> simp [markedOrbitPolynomial, circleInclusion]

/-- Actual centre evaluation used to normalize the marked source directions. -/
@[expose] def markedCentreEvaluation : RotatingW1p hq 2 →L[ℝ] ℂ :=
  ((ContinuousMap.evalCLM ℝ ⟨0, by simp⟩).comp (representativeL hq)).comp
    (RotatingW1p hq 2).subtypeL

/-- The explicit bounded slice removes exactly the two marked source directions. -/
@[expose] def markedModelSlice : RotatingW1p hq 2 →L[ℝ] ℝ × ℝ :=
  ((-Complex.imCLM).comp (markedCentreEvaluation hq)).prod
    (Complex.reCLM.comp (markedCentreEvaluation hq))

/-- The actual closed codimension-two marked source space. -/
def markedSliceSpace : Submodule ℝ (RotatingW1p hq 2) := (markedModelSlice hq).ker

/-- The first actual orbit is normalized to the first coordinate. -/
@[simp] theorem markedModelSlice_orbit_zero : markedModelSlice hq (markedOrbit hq 0) = (1, 0) := by
  change (-((representativeL hq (markedOrbit hq 0).val ⟨0, by simp⟩).im),
    (representativeL hq (markedOrbit hq 0).val ⟨0, by simp⟩).re) = (1, 0)
  rw [representative_markedOrbit]
  simp [markedOrbitPolynomial]

/-- The second actual orbit is normalized to the second coordinate. -/
@[simp] theorem markedModelSlice_orbit_one : markedModelSlice hq (markedOrbit hq 1) = (0, 1) := by
  change (-((representativeL hq (markedOrbit hq 1).val ⟨0, by simp⟩).im),
    (representativeL hq (markedOrbit hq 1).val ⟨0, by simp⟩).re) = (0, 1)
  rw [representative_markedOrbit]
  simp [markedOrbitPolynomial]

/-- The displayed source directions span an actual two-dimensional slice quotient. -/
theorem markedModelSlice_surjective : Surjective (markedModelSlice hq) := by
  rintro ⟨a, b⟩
  refine ⟨a • markedOrbit hq 0 + b • markedOrbit hq 1, ?_⟩
  simp

/-- The slice has codimension two in the actual completed model. -/
theorem markedModelSlice_codimension :
    finrank ℝ (RotatingW1p hq 2 ⧸ (markedSliceSpace hq)) = 2 := by
  calc
    _ = finrank ℝ (ℝ × ℝ) := ((markedModelSlice hq).toLinearMap.quotKerEquivOfSurjective
      (markedModelSlice_surjective hq)).finrank_eq
    _ = 2 := by simp

/-- Removing the two actual source directions preserves equation and marked evaluation. -/
theorem markedModelSlice_recovery (x : RotatingW1p hq 2) :
    ∃ y : (markedSliceSpace hq),
      rotatingDbarL hq 2 y.val = rotatingDbarL hq 2 x ∧
      boundaryEvaluation hq (rotatingLine 2) 1 y.val =
        boundaryEvaluation hq (rotatingLine 2) 1 x := by
  refine ⟨⟨x - (markedModelSlice hq x).1 • markedOrbit hq 0 -
    (markedModelSlice hq x).2 • markedOrbit hq 1, ?_⟩, ?_, ?_⟩
  · change markedModelSlice hq (_ - _) = 0
    simp only [map_sub, map_smul, markedModelSlice_orbit_zero, markedModelSlice_orbit_one]
    generalize markedModelSlice hq x = y
    rcases y with ⟨a, b⟩
    ext <;> simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul,
      mul_one, mul_zero, sub_self, sub_zero]
  · simp only [map_sub, map_smul, rotatingDbarL_markedOrbit, smul_zero, sub_zero]
  · simp only [map_sub, map_smul, boundaryEvaluation_markedOrbit, smul_zero, sub_zero]


/-- The inherited norm and metric, with the literal subtype topology and group fields. -/
@[expose, instance_reducible]
def markedSliceNormedAddCommGroup : NormedAddCommGroup (markedSliceSpace hq) := by
  let N := (markedSliceSpace hq).normedAddCommGroup
  have htop : (inferInstance : TopologicalSpace (markedSliceSpace hq)) =
      N.toMetricSpace.toUniformSpace.toTopologicalSpace := by rfl
  exact
    { toNorm := N.toNorm
      toAddCommGroup := (markedSliceSpace hq).addCommGroup
      toMetricSpace := N.toMetricSpace.replaceTopology htop
      dist_eq := N.dist_eq }


/-- The inherited real scalar action, in the same literal marked-slice norm. -/
@[expose, instance_reducible] def markedSliceNormedSpace :
    letI := markedSliceNormedAddCommGroup hq
    NormedSpace ℝ (markedSliceSpace hq) := by
  letI := markedSliceNormedAddCommGroup hq
  exact
    { __ := (markedSliceSpace hq).module
      norm_smul_le c x := norm_smul_le c (x.val : RotatingW1p hq 2) }


/-- The marked source slice retains actual single-evaluation acceptance. The orbit
subtraction leaves both the equation and evaluation unchanged. -/
@[expose] def markedEquation : (markedSliceSpace hq) →L[ℝ] DiscLp ℂ q :=
  (rotatingDbarL hq 2).comp (markedSliceSpace hq).subtypeL

/-- The marked trace on the actual two-orbit source slice. -/
@[expose] def markedEvaluation : (markedSliceSpace hq) →L[ℝ] rotatingLine 2 (1 : Circle) :=
  (boundaryEvaluation hq (rotatingLine 2) 1).comp (markedSliceSpace hq).subtypeL

set_option backward.isDefEq.respectTransparency false in
/-- The literal interface proposition on the actual two-orbit marked source slice. -/
def markedSingleEvaluationAcceptance : Prop :=
  letI : NormedAddCommGroup (markedSliceSpace hq) := markedSliceNormedAddCommGroup hq
  letI : NormedSpace ℝ (markedSliceSpace hq) := markedSliceNormedSpace hq
  NativeInterface.SingleEvaluationAcceptance (B := markedSliceSpace hq)
    (F := DiscLp ℂ q) (V := rotatingLine 2 (1 : Circle))
    (markedEquation hq) (markedEvaluation hq)


/-- The actual two-orbit source slice retains equation-kernel evaluation acceptance. -/
theorem markedModelSlice_singleEvaluation_acceptance : markedSingleEvaluationAcceptance hq := by
  let := markedSliceNormedAddCommGroup hq
  let := markedSliceNormedSpace hq
  unfold markedSingleEvaluationAcceptance markedEquation markedEvaluation
  apply @twoSlice_singleEvaluation (RotatingW1p hq 2) (DiscLp ℂ q)
    (rotatingLine 2 (1 : Circle)) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance (rotatingDbarL hq 2)
    (boundaryEvaluation hq (rotatingLine 2) 1) (markedModelSlice hq)
    (rotatingDbarL_isFredholm hq 2).1 (markedModelSlice_surjective hq)
  · exact rotatingDbarL_surjective hq (k := 2) (by norm_num)
  · intro v
    have hscalar : ∃ x : RotatingW1p hq 2, rotatingDbarL hq 2 x = 0 ∧
        representativeL hq x.val (circleInclusion 1) = v.val := by
      simpa only [Nat.cast_ofNat] using
        scalar_kernel_evaluation (q := q) hq (2 : ℕ) (1 : Circle) v
    obtain ⟨x, hx, he⟩ := hscalar
    refine ⟨x, hx, ?_⟩
    apply Subtype.ext
    rw [boundaryEvaluation_apply]
    exact he
  · exact markedModelSlice_recovery hq


set_option backward.isDefEq.respectTransparency false in
/-- The actual sliced index equals one. The alias preserves the literal index proposition. -/
def markedIndexOne : Prop :=
  ContinuousLinearMap.index (𝕜 := ℝ) (E := markedSliceSpace hq)
    (F := DiscLp ℂ q) (markedEquation hq) = 1


/-- Removing the two actual marked source directions reduces the scalar index from
three to one. -/
theorem markedModelSlice_index : markedIndexOne hq := by
  unfold markedIndexOne
  have hi := @twoSlice_index (RotatingW1p hq 2) (DiscLp ℂ q)
    inferInstance inferInstance inferInstance inferInstance
    (rotatingDbarL hq 2) (markedModelSlice hq)
    (rotatingDbarL_isFredholm hq 2).1 (markedModelSlice_surjective hq)
  exact hi.trans (by rw [index_rotatingDbarL]; norm_num)


/-- Bijectivity of the actual equation after removing source orbits and fixing evaluation. -/
def markedFixedEvaluationBijective : Prop :=
  Bijective ((markedEquation hq).domRestrict (markedEvaluation hq).ker)

set_option backward.isDefEq.respectTransparency false in
/-- After removing precisely the two actual marked automorphisms, imposing the node
evaluation makes the rotating hemisphere operator bijective. -/
theorem markedModel_fixedEvaluation_bijective : markedFixedEvaluationBijective hq := by
  let := markedSliceNormedAddCommGroup hq
  let := markedSliceNormedSpace hq
  unfold markedFixedEvaluationBijective
  have haccept := @markedModelSlice_singleEvaluation_acceptance q inferInstance hq
  unfold markedSingleEvaluationAcceptance at haccept
  have hdim : finrank ℝ (rotatingLine 2 (1 : Circle)) = 1 := by
    rw [rotatingLine_two_eq_span]
    simpa only [Circle.coe_one] using
      (finrank_span_singleton (K := ℝ) (by norm_num : (1 : ℂ) ≠ 0))
  have hi := markedModelSlice_index hq
  unfold markedIndexOne at hi
  have hindex := hi.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) hdim).symm
  exact @singleEvaluation_fixed_bijective (markedSliceSpace hq)
    (DiscLp ℂ q) (rotatingLine 2 (1 : Circle))
    (markedSliceNormedAddCommGroup hq) (markedSliceNormedSpace hq)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (markedEquation hq) (markedEvaluation hq) haccept hindex

end JainFirst.Native.BlockG2
