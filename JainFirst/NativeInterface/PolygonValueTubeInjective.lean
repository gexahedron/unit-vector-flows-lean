module

public import JainFirst.NativeInterface.PolygonClassicalJet
import all JainFirst.NativeInterface.PolygonValueTube

/-! A frame displacement is determined by its actual continuous values,
and a regional value is determined by the genuine tube map. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {V H M P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

local notation "W" => PolygonW1p S d F p

omit [IsManifold I ∞ M] in
theorem read_injective (hS : S.Valid d) : Injective T.read := by
  intro v w he
  apply sub_eq_zero.mp
  let a : W := v-w
  have ha : T.read a = 0 := by rw [map_sub,he,sub_self]
  have hv (z : ℂ) (hz : z ∈ d.surface) : T.valueAt a z = 0 := by
    rw [T.valueAt_eq hz,ha,FunLike.coe_zero,Pi.zero_apply]
  have hs : ContDiffOn ℝ ∞ (T.valueAt a) d.surface :=
    contDiffOn_const.congr (fun z hz ↦ hv z hz)
  have hr := T.valueAt_rawJet_of_contDiffOn hS a hs
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hr,ae_mem_polygonOpenDisc S,Lp.coeFn_zero (V × V × V) p S.measure]
    with z hz hzo ht
  have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hzo
  have hDeriv : fderivWithin ℝ (T.valueAt a) d.surface z = 0 := by
    exact (fderivWithin_congr' hv hzs).trans (fderivWithin_const_apply (0 : V))
  change a.val z = (0 : Lp (V × V × V) p S.measure) z
  rw [hz,weightedJet,hv z hzs,hDeriv]
  simpa only [Prod.mk_zero_zero,zero_apply,smul_zero,Pi.zero_apply] using ht.symm

set_option linter.unusedSectionVars false in
theorem eq_state_of_map_eqOn (hS : S.Valid d) {U : Set P}
    {b c : W × P} (hb : b ∈ T.region U) (hc : c ∈ T.region U)
    (hParam : b.2 = c.2) (hMap : EqOn (T.map b.1) (T.map c.1) d.surface) : b = c := by
  refine Prod.ext (T.read_injective hS ?_) hParam
  apply BoundedContinuousFunction.ext
  intro w
  rw [← T.valueAt_eq w.property,← T.valueAt_eq w.property]
  exact T.tube_injective w.val w.property (T.valueAt_ball hb w.property)
    (T.valueAt_ball hc w.property) (hMap w.property)

end JainFirst.NativeInterface.PolygonValueTube
