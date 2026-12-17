module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-!
# Small physical probes in the original weighted source

At any interior strip point the actual unweighted value reader is
surjective, by a smooth compact interior bump with zero boundary trace.
A finite family of prescribed values can be scaled by one positive
constant into any supplied positive source ball. The source, weight,
trace planes and value reader are the original ones.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Every model vector is realized by an actual smooth compact interior
state of the supplied tube, with zero trace on both original edges. -/
theorem exists_interior_source_probe
    (T : SpatialStripTube I (M := M) δ planes)
    {z : Point} (hz : z ∈ openStrip) (v : E) :
    ∃ x : StripW1p δ planes 4, T.fullBoundedValue x z = v := by
  obtain ⟨ξ, hξ, hcompact, htrace, hvalue⟩ := exists_interior_bump hz v
  have hplanes (s : ℝ) :
      ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
    rw [(htrace s).1, (htrace s).2]
    exact ⟨(planes false s).zero_mem, (planes true s).zero_mem⟩
  obtain ⟨x, hjet, _⟩ :=
    mem_stripW1p_of_hasCompactSupport δ planes hξ hcompact hplanes
  exact ⟨x, (T.fullBoundedValue_smooth ξ x hξ hjet
    (Ioo_subset_Icc_self hz)).trans hvalue⟩

/-- All finitely many physical probe values use one strictly positive
scale and remain in the exact supplied closed ball of the original
source. No replacement norm or enlargement of the trace domain occurs. -/
theorem exists_small_interior_source_probes
    (T : SpatialStripTube I (M := M) δ planes)
    {z : Point} (hz : z ∈ openStrip) {ι : Type*} [Fintype ι]
    (v : ι → E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∃ x : ι → StripW1p δ planes 4,
      (∀ j, x j ∈ closedBall (0 : StripW1p δ planes 4) ρ) ∧
      (∀ j, T.fullBoundedValue (x j) z = ε • v j) := by
  classical
  choose x hx using fun j ↦ exists_interior_source_probe T hz (v j)
  let c : ℝ := (∑ j, ‖x j‖) + 1
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let ε : ℝ := ρ / c
  have hε : 0 < ε := div_pos hρ hc
  have hεc : ε * c = ρ := by
    dsimp [ε]
    exact div_mul_cancel₀ ρ hc.ne'
  refine ⟨ε, hε, fun j ↦ ε • x j, ?_, ?_⟩
  · intro j
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hj : ‖x j‖ ≤ c := by
      exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k))
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left hj hε.le).trans hεc.le
  · intro j
    change (T.fullBoundedValue (ε • x j)) z = _
    rw [map_smul]
    change ε • T.fullBoundedValue (x j) z = _
    rw [hx j]

/-- The same finite probes can be placed in any supplied source ball
before an arbitrary genuine source equivalence. The inverse operator
norm only controls the positive rescaling; the ball and equivalence
appearing in the conclusion are unchanged. -/
theorem exists_small_transported_source_probes
    {planes₀ : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes)
    (g : StripW1p δ planes₀ 4 ≃L[ℝ] StripW1p δ planes 4)
    {z : Point} (hz : z ∈ openStrip) {ι : Type*} [Fintype ι]
    (v : ι → E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∃ x : ι → StripW1p δ planes₀ 4,
      (∀ j, x j ∈ closedBall (0 : StripW1p δ planes₀ 4) ρ) ∧
      (∀ j, T.fullBoundedValue (g (x j)) z = ε • v j) := by
  let c : ℝ := ‖g.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let r : ℝ := ρ / c
  have hr : 0 < r := div_pos hρ hc
  obtain ⟨ε, hε, y, hy, hvalue⟩ :=
    exists_small_interior_source_probes T hz v hr
  refine ⟨ε, hε, fun j ↦ g.symm (y j), ?_, ?_⟩
  · intro j
    rw [mem_closedBall, dist_zero_right]
    have hj : ‖y j‖ ≤ r := by
      simpa only [mem_closedBall, dist_zero_right] using hy j
    calc
      ‖g.symm (y j)‖ ≤ ‖g.symm.toContinuousLinearMap‖ * ‖y j‖ :=
        g.symm.toContinuousLinearMap.le_opNorm (y j)
      _ ≤ ‖g.symm.toContinuousLinearMap‖ * r :=
        mul_le_mul_of_nonneg_left hj
          (norm_nonneg g.symm.toContinuousLinearMap)
      _ ≤ c * r :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
      _ = ρ := by
        rw [mul_comm]
        exact div_mul_cancel₀ ρ hc.ne'
  · intro j
    rw [g.apply_symm_apply]
    exact hvalue j

end JainFirst.Unconditional.ContinuationPhysicalPhase
