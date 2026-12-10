module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Recover norm continuity from finitely many moving physical probes

An isometry is uniformly Lipschitz. Thus continuous images of continuous
moving test vectors imply continuity on their fixed values at the base.
A finite basis then reconstructs the operator in its norm topology.
No norm-continuity of the isometries is an input.
-/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E F Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Moving isometric probes recover the image of the fixed base vector.
The estimate uses only the isometry norm bound, not operator continuity. -/
theorem tendsto_isometry_apply_of_moving_test
    {l : Filter Q} (e : Q → E ≃ₗᵢ[ℝ] F) (e₀ : E ≃ₗᵢ[ℝ] F)
    (v : Q → E) (v₀ : E) (hv : Tendsto v l (𝓝 v₀))
    (himage : Tendsto (fun q ↦ e q (v q)) l (𝓝 (e₀ v₀))) :
    Tendsto (fun q ↦ e q v₀) l (𝓝 (e₀ v₀)) := by
  have hbound (q : Q) :
      dist (e q v₀) (e₀ v₀) ≤ dist (v q) v₀ + dist (e q (v q)) (e₀ v₀) := by
    calc
      _ ≤ dist (e q v₀) (e q (v q)) + dist (e q (v q)) (e₀ v₀) :=
        dist_triangle _ _ _
      _ = _ := by rw [(e q).dist_map, dist_comm v₀]
  have hzero : Tendsto
      (fun q ↦ dist (v q) v₀ + dist (e q (v q)) (e₀ v₀)) l (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_iff_dist_tendsto_zero.1 hv).add
        (tendsto_iff_dist_tendsto_zero.1 himage)
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) hbound hzero)

variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι]

private theorem sum_basis_readers (b : Module.Basis ι ℝ E) (L : E →L[ℝ] F) :
    (∑ i, ((b.coord i).toContinuousLinearMap).smulRight (L (b i))) = L := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  simpa only [sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, map_sum, map_smul] using
    congrArg L (b.sum_repr v)

/-- Convergence on a finite basis is convergence in operator norm.
The proof is the explicit finite sum of continuous rank-one readers. -/
theorem tendsto_continuousLinearMap_of_basis
    (b : Module.Basis ι ℝ E) {l : Filter Q}
    (L : Q → E →L[ℝ] F) (L₀ : E →L[ℝ] F)
    (h : ∀ i, Tendsto (fun q ↦ L q (b i)) l (𝓝 (L₀ (b i)))) :
    Tendsto L l (𝓝 L₀) := by
  classical
  have hi (i : ι) : Tendsto
      (fun q ↦ ((b.coord i).toContinuousLinearMap).smulRight (L q (b i))) l
      (𝓝 (((b.coord i).toContinuousLinearMap).smulRight (L₀ (b i)))) := by
    have hc : Continuous (fun v : F ↦ ((b.coord i).toContinuousLinearMap).smulRight v) :=
      isBoundedBilinearMap_smulRight.continuous.comp
        (continuous_const.prodMk continuous_id)
    exact (hc.tendsto _).comp (h i)
  have hs := tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
  simpa only [sum_basis_readers] using hs

/-- At one base parameter, finitely many moving physical probes
determine norm-continuity of the given actual isometry. A common nonzero
rescaling permits every test state to fit in the original source ball. -/
theorem continuousAt_isometry_of_moving_basis_probes
    [TopologicalSpace Q] (b : Module.Basis ι ℝ E)
    (e : Q → E ≃ₗᵢ[ℝ] F) (q₀ : Q)
    (v : ι → Q → E) (ε : ℝ) (hε : ε ≠ 0)
    (hv : ∀ i, ContinuousAt (v i) q₀)
    (himage : ∀ i, ContinuousAt (fun q ↦ e q (v i q)) q₀)
    (hbase : ∀ i, v i q₀ = ε • b i) :
    ContinuousAt (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) q₀ := by
  apply tendsto_continuousLinearMap_of_basis b
  intro i
  have ht := tendsto_isometry_apply_of_moving_test e (e q₀)
    (v i) (v i q₀) (hv i) (himage i)
  rw [hbase i] at ht
  have hs : Tendsto (fun q ↦ ε⁻¹ • e q (ε • b i)) (𝓝 q₀)
      (𝓝 (ε⁻¹ • e q₀ (ε • b i))) :=
    tendsto_const_nhds.smul ht
  simpa only [map_smul, smul_smul, inv_mul_cancel₀ hε, one_smul,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hs


/-- Continuous images of enough small original source states recover norm
continuity on the entire supplied parameter neighborhood. The probe states
may depend on the base point of this continuity argument; the isometry,
source ball, and reader family remain fixed. -/
theorem continuousOn_isometry_of_source_ball_probes
    {X : Type} [PseudoMetricSpace X] [Zero X] [TopologicalSpace Q]
    (b : Module.Basis ι ℝ E) (e : Q → E ≃ₗᵢ[ℝ] F)
    (read : Q → X → E) (N : Set Q) (ρ : ℝ)
    (hread : ∀ x, ContinuousOn (fun q ↦ read q x) N)
    (himage : ∀ x ∈ closedBall (0 : X) ρ,
      ContinuousOn (fun q ↦ e q (read q x)) N)
    (hprobes : ∀ q ∈ N, ∃ ε : ℝ, ε ≠ 0 ∧ ∃ x : ι → X,
      (∀ i, x i ∈ closedBall (0 : X) ρ) ∧
      (∀ i, read q (x i) = ε • b i)) :
    ContinuousOn (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) N := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro q₀
  obtain ⟨ε, hε, x, hx, hvalue⟩ := hprobes q₀.val q₀.property
  apply continuousAt_isometry_of_moving_basis_probes b
    (fun q : N ↦ e q.val) q₀ (fun i q ↦ read q.val (x i)) ε hε
  · intro i
    exact (continuousOn_iff_continuous_domRestrict.1 (hread (x i))).continuousAt
  · intro i
    exact (continuousOn_iff_continuous_domRestrict.1
      (himage (x i) (hx i))).continuousAt
  · exact hvalue
end JainFirst.Unconditional.ContinuationPhysicalPhase

