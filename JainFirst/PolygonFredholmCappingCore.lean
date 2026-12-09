module

public import JainFirst.PolygonFredholmCapping
public import JainFirst.PolygonFredholmEndCompactness
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import all JainFirst.PolygonFredholmCapping

/-!
# Checking capping identities on smooth cores

The excision error is compact when, on a dense source core, it is a compact bulk error
plus finitely many bounded insertions of exponentially decaying end coefficients. The
tail compactness proof uses local Rellich estimates in the same completion. The exact
nonlinear derivative identity likewise extends from first variations on a dense core.

All coordinates are those of `CappingData`. These results do not construct a capped
boundary loop, a bounded coordinate equivalence, or the geometric first-variation and
coefficient formulas required in their hypotheses.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace JainFirst.PolygonFredholm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  {hp : 2 < p} {m : ℕ} {B F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem clm_eq_of_dense_core {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D T : U →L[ℝ] V) (S : Submodule ℝ U) (hS : Dense (S : Set U))
    (h : ∀ b ∈ S, D b = T b) : D = T := by
  ext b
  have hsubset : (S : Set U) ⊆ {b | D b = T b} := fun b hb ↦ h b hb
  exact (closure_minimal hsubset (isClosed_eq D.continuous T.continuous)) (hS b)

/-- Dense smooth first variations identify the entire bounded nonlinear derivative,
including all marked-point variables. Only differentiability at the centre is required. -/
theorem CappingData.realizesLinearization_of_directional_core
    (C : CappingData hp m B F) (f : B → F) (hf : DifferentiableAt ℝ f 0)
    (S : Submodule ℝ B) (hS : Dense (S : Set B))
    (hvariation : ∀ b ∈ S,
      HasDerivAt (fun t : ℝ ↦ C.targetEquiv (f (t • b)))
        ((C.fixedOperator.coprod C.parameterOperator) (C.sourceEquiv b)) 0) :
    C.RealizesLinearization (fderiv ℝ f 0) := by
  apply clm_eq_of_dense_core _ _ S hS
  intro b hb
  have hline : HasDerivAt (fun t : ℝ ↦ t • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
  have hd := C.targetEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 hf.hasFDerivAt
  have hd' : HasFDerivAt (fun c ↦ C.targetEquiv (f c))
      (C.targetEquiv.toContinuousLinearMap.comp (fderiv ℝ f 0))
      ((fun t : ℝ ↦ t • b) 0) := by
    simpa only [Function.comp_def, zero_smul, ContinuousLinearEquiv.coe_coe] using hd
  have hactual : HasDerivAt (fun t : ℝ ↦ C.targetEquiv (f (t • b)))
      (C.targetEquiv (fderiv ℝ f 0 b)) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using hd'.comp_hasDerivAt 0 hline
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    using hactual.unique (hvariation b hb)

/-- Compact bulk errors and finitely many decaying end errors prove the exact
compactness clause of capping. Both the formula and its coordinate bounds refer to
the given completion. The formula need only be checked on its dense smooth core. -/
theorem CappingData.compactComparison_of_decaying_end_errors
    (C : CappingData hp m B F)
    (hloop : DiscSobolev.IsC1TotallyRealBoundary (DiscSobolev.circlePlanes C.boundaryLoop))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] (μ : ι → Measure (ℝ × ℝ))
    (V : ∀ j, (C.fixedSource × C.capSource) →L[ℝ] Lp W p (μ j))
    (a : ∀ j, Lp (W →L[ℝ] (Fin C.rank → ℂ)) ∞ (μ j))
    (insert : ∀ j, Lp (Fin C.rank → ℂ) p (μ j) →L[ℝ]
      DiscSobolev.DiscLp (Fin C.rank → ℂ) p)
    (bulk : (C.fixedSource × C.capSource) →L[ℝ]
      DiscSobolev.DiscLp (Fin C.rank → ℂ) p)
    (hbulk : IsCompactOperator bulk)
    (hlocal : ∀ j (n : ℕ), IsCompactOperator
      ((LpToLpRestrictCLM (ℝ × ℝ) W ℝ (μ j) p {z | |z.1| ≤ (n : ℝ)}).comp (V j)))
    (c κ : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (hκ : ∀ j, 0 < κ j)
    (hdecay : ∀ j, ∀ᵐ z ∂μ j, ‖a j z‖ ≤ c j * Real.exp (-κ j * |z.1|))
    (S : Submodule ℝ (C.fixedSource × C.capSource))
    (hS : Dense (S : Set (C.fixedSource × C.capSource)))
    (hformula : ∀ b ∈ S,
      C.discTargetEquiv (C.fixedOperator.prodMap C.capOperator b) -
        C.discOperator (C.discSourceEquiv b) =
          bulk b + ∑ j, insert j (Lp.operatorMultiplication p (a j) (V j b))) :
    C.CompactComparison := by
  classical
  let T := fun j ↦ (insert j).comp ((Lp.operatorMultiplication p (a j)).comp (V j))
  have hT (j : ι) : IsCompactOperator (T j) :=
    (isCompactOperator_coefficient_of_strip_exponential_decay (V j) (a j)
      (hlocal j) (hc j) (hκ j) (hdecay j)).clm_comp (insert j)
  have hsum : IsCompactOperator
      (↑(∑ j, T j) : (C.fixedSource × C.capSource) →
        DiscSobolev.DiscLp (Fin C.rank → ℂ) p) := by
    exact (compactOperator (RingHom.id ℝ) _ _).sum_mem (fun j _ ↦ hT j)
  refine ⟨hloop, ?_⟩
  have heq :
      C.discTargetEquiv.toContinuousLinearMap.comp (C.fixedOperator.prodMap C.capOperator) -
        C.discOperator.comp C.discSourceEquiv.toContinuousLinearMap = bulk + ∑ j, T j := by
    apply clm_eq_of_dense_core _ _ S hS
    intro b hb
    simpa only [sub_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, T]
      using hformula b hb
  rw [heq]
  exact hbulk.add hsum

end JainFirst.PolygonFredholm
