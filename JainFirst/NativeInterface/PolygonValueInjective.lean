module

public import JainFirst.NativeInterface.PolygonClassicalJet
import all JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.NativeInterface.Sobolev

/-! The physical value reader determines the original completed polygon jet. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

/-- Zero physical value forces zero of all three original weighted jet slots. -/
theorem eq_zero_of_read_eq_zero (hS : S.Valid d) (v : PolygonW1p S d F p)
    (hv : T.read v = 0) : v = 0 := by
  have hValue : T.valueAt v = (fun _ : ℂ ↦ (0 : V)) := by
    funext w
    by_cases hw : w ∈ d.surface
    · rw [T.valueAt_eq hw, hv]
      rfl
    · simp only [valueAt, dite_eq_right hw]
  have hSmooth : ContDiffOn ℝ ∞ (T.valueAt v) d.surface := by
    rw [hValue]
    exact contDiffOn_const
  have hRaw := T.valueAt_rawJet_of_contDiffOn hS v hSmooth
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hRaw, Lp.coeFn_zero (V × V × V) p S.measure] with w hw hzero
  change v.val w = (0 : Lp (V × V × V) p S.measure) w
  rw [hw, hzero, hValue]
  simp only [weightedJet, fderivWithin_const_apply, zero_apply, Prod.mk_zero_zero, smul_zero]
  rfl

/-- The bounded actual value reader is injective on the declared polygon completion. -/
theorem read_injective (hS : S.Valid d) : Injective T.read := by
  intro v w h
  apply sub_eq_zero.mp
  apply T.eq_zero_of_read_eq_zero hS
  rw [map_sub, h, sub_self]

include T in
/-- Agreement of the weighted value slots already forces agreement of both
derivative slots in the original completion, by uniqueness of the physical weak derivative. -/
theorem eq_of_weightedValue_ae (hS : S.Valid d) (v w : PolygonW1p S d F p)
    (h : (fun z ↦ (v.val z).1) =ᵐ[S.measure] fun z ↦ (w.val z).1) : v = w := by
  let ν := (volume : Measure ℂ).restrict Floer.openDisc
  have hν := (polygonVolume_absolutelyContinuous hS).ae_eq h
  have hValue : T.valueAt v =ᵐ[ν] T.valueAt w := by
    filter_upwards [T.valueAt_ae_openDisc hS v, T.valueAt_ae_openDisc hS w, hν]
      with z hv hw hz
    rw [hv, hw]
    simp only [polygonEuclideanJetCoefficient_apply, Prod.smul_fst, hz]
  have hDeriv : (fun z ↦ (polygonEuclideanJetCoefficient S z (v.val z)).2) =ᵐ[ν]
      fun z ↦ (polygonEuclideanJetCoefficient S z (w.val z)).2 :=
    ((T.valueAt_hasWeakFDeriv_openDisc hS v).congr_ae hValue).ae_eq
      (T.valueAt_hasWeakFDeriv_openDisc hS w)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h, (polygonMeasure_absolutelyContinuous_disc S).ae_eq hDeriv,
    ae_mem_polygonOpenDisc S] with z hv hd hz
  have hsz := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hFirst : (polygonEuclideanJetCoefficient S z (v.val z)).1 =
      (polygonEuclideanJetCoefficient S z (w.val z)).1 := by
    simp only [polygonEuclideanJetCoefficient_apply, Prod.smul_fst, hv]
  have hJet := Prod.ext hFirst hd
  calc
    v.val z = S.weight z •
        ((polygonEuclideanJetCoefficient S z (v.val z)).1,
          (polygonEuclideanJetCoefficient S z (v.val z)).2 (S.first z),
          (polygonEuclideanJetCoefficient S z (v.val z)).2 (S.second z)) :=
      (weightedSlots_polygonEuclideanJetCoefficient hS hsz (v.val z)).symm
    _ = S.weight z •
        ((polygonEuclideanJetCoefficient S z (w.val z)).1,
          (polygonEuclideanJetCoefficient S z (w.val z)).2 (S.first z),
          (polygonEuclideanJetCoefficient S z (w.val z)).2 (S.second z)) := by rw [hJet]
    _ = w.val z := weightedSlots_polygonEuclideanJetCoefficient hS hsz (w.val z)

end JainFirst.NativeInterface.PolygonValueTube
