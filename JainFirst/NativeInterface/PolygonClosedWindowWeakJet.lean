module

public import JainFirst.NativeInterface.PolygonWeakGlobalJet
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables

/-! The actual polygon weak jets retain local (Lᵖ) control up to a labelled
boundary when read in smooth half-plane source coordinates. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- This source change gives the true weak derivative on the open part and
its local bounds on the full closed-side window. -/
theorem comp_closedWindow_weakJet (hS : S.Valid d) (v : PolygonW1p S d F p)
    {U K : Set ℂ} (hU : IsOpen U) (hK : K ⊆ U) {Φ : ℂ → ℂ}
    (hΦ : ContDiffOn ℝ 1 Φ U) (hInj : InjOn Φ K)
    (hDet : ∀ z ∈ K, (fderiv ℝ Φ z).det ≠ 0)
    (hMap : MapsTo Φ K d.surface) (hInt : MapsTo Φ (interior K) Floer.openDisc) :
    let value := T.valueAt v ∘ Φ
    let D (z : ℂ) := ((polygonEuclideanJetCoefficient S (Φ z) (v.val (Φ z))).2).comp (fderiv ℝ Φ z)
    ContinuousOn value K ∧ MemLpLoc p K value ∧
      HasWeakFDerivOn volume (Opens.interior K) value D ∧ MemLpLoc p K D := by
  let D₀ (w : ℂ) := (polygonEuclideanJetCoefficient S w (v.val w)).2
  have hVal : ContinuousOn (T.valueAt v ∘ Φ) K :=
    (T.continuousOn_valueAt v).comp (hΦ.continuousOn.mono hK) hMap
  have hD : MemLpLoc p d.surface D₀ :=
    (polygonW1p_memLpLoc_physicalJet hS v).clm_comp (ContinuousLinearMap.snd ℝ V (ℂ →L[ℝ] V))
  refine ⟨hVal, hVal.memLpLoc, ?_, hD.comp_fderiv_contDiffOn_diffeo hU hΦ hInj hDet hK hMap⟩
  exact (T.valueAt_hasWeakFDeriv_openDisc hS v).comp_contDiffOn_diffeo
    (hΦ.mono (interior_subset.trans hK)) (hInj.mono interior_subset)
    (fun z hz ↦ hDet z (interior_subset hz)) hInt

end JainFirst.NativeInterface.PolygonValueTube
