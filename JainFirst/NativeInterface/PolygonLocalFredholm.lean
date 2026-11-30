module

public import JainFirst.NativeInterface.PolygonFinitePartition
public import JainFirst.Native.FiniteLocalParametrix
import all JainFirst.NativeInterface.Sobolev

/-! Local inverses on heterogeneous body and end models assemble on the
original polygon completion using their actual physical value readbacks. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n+1) → ℂ → Submodule ℝ V}
  {ι : Type} [Fintype ι]

local notation "W" => PolygonW1p S d F p
local notation "Y" => Lp V p S.measure

/-- Actual scalar readbacks and compact commutators suffice for Fredholmness
on the original polygon spaces; no replacement source or target is introduced. -/
theorem polygon_isFredholm_of_localModels
    (T : PolygonValueTube (I := I) (M := M) d S F p) (hS : S.Valid d)
    (D : W →L[ℝ] Y)
    {X' Y' : ι → Type}
    [∀ i, NormedAddCommGroup (X' i)] [∀ i, NormedSpace ℝ (X' i)]
    [∀ i, NormedAddCommGroup (Y' i)] [∀ i, NormedSpace ℝ (Y' i)]
    (model : ∀ i, X' i ≃L[ℝ] Y' i)
    (readX : ∀ i, W →L[ℝ] X' i) (writeX : ∀ i, X' i →L[ℝ] W)
    (readY : ∀ i, Y →L[ℝ] Y' i) (writeY : ∀ i, Y' i →L[ℝ] Y)
    (ρ : ι → ℂ → ℝ)
    (hX : ∀ i (v : W),
      (fun z ↦ ((writeX i (readX i v)).val z).1) =ᵐ[S.measure]
        fun z ↦ ρ i z • (v.val z).1)
    (hY : ∀ i (v : Y), (writeY i (readY i v) : ℂ → V) =ᵐ[S.measure]
      fun z ↦ ρ i z • v z)
    (hpartition : ∀ᵐ z ∂S.measure, ∑ i, ρ i z = 1)
    (hin : ∀ i, IsCompactOperator
      ((model i).toContinuousLinearMap.comp (readX i) - (readY i).comp D))
    (hout : ∀ i, IsCompactOperator
      (D.comp (writeX i) - (writeY i).comp (model i).toContinuousLinearMap)) :
    D.IsFredholm := by
  classical
  let coefficient (i : ι) (z : ℂ) : V →L[ℝ] V :=
    ρ i z • ContinuousLinearMap.id ℝ V
  have hCoeff : ∀ᵐ z ∂S.measure, ∀ a : V, ∑ i, coefficient i z a = a := by
    filter_upwards [hpartition] with z hz
    intro a
    simp only [coefficient, smul_apply, ContinuousLinearMap.id_apply]
    rw [← Finset.sum_smul, hz, one_smul]
  have hSource := polygonLocalPartition_source T hS readX writeX coefficient hX hCoeff
  have hTarget := polygonLocalPartition_target readY writeY coefficient hY hCoeff
  obtain ⟨hLeft,hRight⟩ := Native.Slice.Block.finiteLocalParametrix_compact_defects
    D model readX writeX readY writeY hSource hTarget hin hout
  exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hLeft hRight

end JainFirst.NativeInterface
