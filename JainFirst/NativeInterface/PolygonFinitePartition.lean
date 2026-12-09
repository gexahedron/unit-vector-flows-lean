module

public import JainFirst.NativeInterface.PolygonValueInjective
import all JainFirst.NativeInterface.Sobolev

/-! Local read/write maps reconstruct the original completed polygon spaces.
The source identity follows from the physical weak derivative, so no separate
identity of the two derivative slots is assumed. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  {ι : Type} [Fintype ι]

local notation "W" => PolygonW1p S d F p

/-- Exact local value reconstruction implies reconstruction of the entire
original weighted Sobolev jet. The local source spaces may differ. -/
theorem polygonLocalPartition_source
    (T : PolygonValueTube (I := I) (M := M) d S F p) (hS : S.Valid d)
    {X : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    (read : ∀ i, W →L[ℝ] X i) (write : ∀ i, X i →L[ℝ] W)
    (coefficient : ι → ℂ → V →L[ℝ] V)
    (hlocal : ∀ i (v : W),
      (fun z ↦ ((write i (read i v)).val z).1) =ᵐ[S.measure]
        fun z ↦ coefficient i z (v.val z).1)
    (hpartition : ∀ᵐ z ∂S.measure, ∀ a : V, ∑ i, coefficient i z a = a) :
    (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ W := by
  classical
  ext1 v
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  apply T.eq_of_weightedValue_ae hS
  have hsum : (∑ i, write i (read i v)).val = ∑ i, (write i (read i v)).val := by
    exact map_sum (W).subtype _ _
  rw [hsum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ (write i (read i v)).val),
    ae_all_iff.2 (fun i ↦ hlocal i v), hpartition] with z hs hl hp
  rw [hs]
  simp only [Finset.sum_apply, Prod.fst_sum]
  simp_rw [hl]
  exact hp _

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
/-- The same exact local coefficient partition reconstructs the original
polygon equation target, with its declared measure. -/
theorem polygonLocalPartition_target
    {Y : ι → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (read : ∀ i, Lp V p S.measure →L[ℝ] Y i)
    (write : ∀ i, Y i →L[ℝ] Lp V p S.measure)
    (coefficient : ι → ℂ → V →L[ℝ] V)
    (hlocal : ∀ i (v : Lp V p S.measure),
      (write i (read i v) : ℂ → V) =ᵐ[S.measure] fun z ↦ coefficient i z (v z))
    (hpartition : ∀ᵐ z ∂S.measure, ∀ a : V, ∑ i, coefficient i z a = a) :
    (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ (Lp V p S.measure) := by
  classical
  ext1 v
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ write i (read i v)),
    ae_all_iff.2 (fun i ↦ hlocal i v), hpartition] with z hs hl hp
  rw [hs, Finset.sum_apply]
  simp_rw [hl]
  exact hp _

end JainFirst.NativeInterface
