module

public import JainFirst.NativeInterface.PolygonValueDecay
public import JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! The actual completed polygon displacement tends to zero uniformly on
each prescribed closed transverse end interval. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.PolygonValueTube

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {n : ℕ} {d : Domain n} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  {S : SobolevData} {F : Fin (n+1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem tendstoUniformlyOn_valueAt_end (Q : Perturbation (form := form) d) (hS : S.Valid d)
    {δ : ℝ} (hδ : 0 < δ) (hC : CylindricalOnEnds Q S δ) (hp : 2 < p)
    (b : PolygonW1p S d F p) (i : Fin (n+1)) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦ T.valueAt b ((Q.endChart i).toFun (s,t)))
      (fun _ ↦ (0 : V)) (endFilter (decide (i = 0))) univ := by
  obtain ⟨C,_,hBound⟩ := exists_polygonValueRepresentative_end_bound Q hS hδ.le hC hp F T.read T.read_realizes
  let l := endFilter (decide (i = 0))
  have ha : Tendsto (fun s : ℝ ↦ |s|) l atTop := by
    by_cases h : i = 0
    · simpa [l,endFilter,h] using (show Tendsto (fun s : ℝ ↦ |s|) atBot atTop from tendsto_abs_atBot_atTop)
    · simpa [l,endFilter,h] using (show Tendsto (fun s : ℝ ↦ |s|) atTop atTop from tendsto_abs_atTop_atTop)
  have ha' : Tendsto (fun z : ℝ ↦ |z| - 1) l atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).comp ha
  have hExp : Tendsto (fun s : ℝ ↦ Real.exp (-δ * (|s| - 1))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (ha'.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
  have hZero : Tendsto (fun s : ℝ ↦ C * Real.exp (-δ * (|s| - 1)) * ‖b‖) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hExp.const_mul C).mul_const ‖b‖
  have hLen : ∀ᶠ s : ℝ in l, if i = 0 then s ≤ -1 else 1 ≤ s := by
    by_cases h : i = 0
    · simpa [l,endFilter,h] using eventually_le_atBot (-1 : ℝ)
    · simpa [l,endFilter,h] using eventually_ge_atTop (1 : ℝ)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [(tendsto_order.1 hZero).2 ε hε,hLen,eventually_mem_endHalfStrip (decide (i = 0))]
    with s hs hL hIn t _
  have hq := hIn t.val t.property
  rw [T.valueAt_eq ((Q.endChart i).mapsTo_surface hq)]
  simpa only [dist_zero_left,dist_zero_right] using (hBound i (s,t.val) hq hL b).trans_lt hs

end JainFirst.NativeInterface.PolygonValueTube
