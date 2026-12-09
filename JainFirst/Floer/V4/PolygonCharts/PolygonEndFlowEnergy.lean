module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFiniteEnergy
public import JainFirst.NativeInterface.PolygonEndResidual
public import JainFirst.StripEnergyClass
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.PolygonEndResidual
import all JainFirst.StripEnergyClass
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Original polygon energy after its actual Hamiltonian flow transport. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L) (hD : D.MatchesEnds)
  (hform : form.IsSymplectic) {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Q" => D.polygonData n X d
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)

include hD hform

/-- The straightened actual end has finite symplectic area, obtained from the
original polygon energy and the same prescribed Hamiltonian one-form. -/
theorem integrableOn_polygonEndFlow_area :
    IntegrableOn (fun q : ℝ × ℝ ↦ form.eval₂ (v q)
      (mfderiv P I v q (1, 0)) (mfderiv P I v q (0, 1)))
      (interior (endHalfStrip (decide (i = 0)))) := by
  have hs : ContMDiffOn P I ∞ (u.toFun ∘ e) (endHalfStrip (decide (i = 0))) :=
    u.smooth.comp ((D.polygonData n X d).endChart i).smooth.contMDiffOn
      ((D.polygonData n X d).endChart i).mapsTo_surface
  refine (u.integrableOn_end_energyDensity i).congr_fun (fun q hq ↦ ?_)
    isOpen_interior.measurableSet
  dsimp only
  rw [D.derivative_endChart_eq hD X d u.toFun u.smooth i hq (1, 0),
    D.derivative_endChart_eq hD X d u.toFun u.smooth i hq (0, 1)]
  simp only [zero_smul, one_smul, sub_zero]
  exact (chordFlowRawEnd_area B hform
    (hs.contMDiffAt (mem_interior_iff_mem_nhds.mp hq))).symm

omit hD hform in
/-- Including the two sides and the finite endpoint does not change the
Lebesgue integral on a positive half-strip. -/
theorem restrict_positiveHalfStrip_eq_open (a : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ici a ×ˢ Icc (0 : ℝ) 1) =
      volume.restrict (Ioi a ×ˢ Ioo (0 : ℝ) 1) := by
  apply Measure.restrict_congr_set
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici.symm Ioo_ae_eq_Icc.symm

omit hD hform in
/-- The negative half-strip has the same area with or without its boundary. -/
theorem restrict_negativeHalfStrip_eq_open (a : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Iic a ×ˢ Icc (0 : ℝ) 1) =
      volume.restrict (Iio a ×ˢ Ioo (0 : ℝ) 1) := by
  apply Measure.restrict_congr_set
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Iio_ae_eq_Iic.symm Ioo_ae_eq_Icc.symm

/-- The exact closed-strip area hypothesis for a positive polygon end. -/
theorem integrableOn_polygonEndFlow_positive_closed (hi : i ≠ 0) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (stripSymplecticAreaDensity form v) (Ici a ×ˢ Icc (0 : ℝ) 1) := by
  have hsub : Ioi a ×ˢ Ioo (0 : ℝ) 1 ⊆ interior (endHalfStrip (decide (i = 0))) := by
    intro q hq
    apply (mem_interior_endHalfStrip_iff _ _).2
    exact ⟨by simpa [hi] using ha.trans hq.1, hq.2⟩
  have harea := (integrableOn_polygonEndFlow_area D hD hform X d u i).mono_set hsub
  rw [IntegrableOn, restrict_positiveHalfStrip_eq_open]
  apply harea.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
  have hS : S ∈ 𝓝 q := prod_mem_nhds univ_mem (Icc_mem_nhds hq.2.1 hq.2.2)
  rw [stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds hS,
    ← SmoothBundleForm.eval₂_apply]

/-- The exact closed-strip area hypothesis on the original negative output end. -/
theorem integrableOn_polygonEndFlow_negative_closed (hi : i = 0) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (stripSymplecticAreaDensity form v) (Iic (-a) ×ˢ Icc (0 : ℝ) 1) := by
  have hsub : Iio (-a) ×ˢ Ioo (0 : ℝ) 1 ⊆ interior (endHalfStrip (decide (i = 0))) := by
    intro q hq
    apply (mem_interior_endHalfStrip_iff _ _).2
    exact ⟨by simpa [hi] using hq.1.trans (neg_lt_zero.mpr ha), hq.2⟩
  have harea := (integrableOn_polygonEndFlow_area D hD hform X d u i).mono_set hsub
  rw [IntegrableOn, restrict_negativeHalfStrip_eq_open]
  apply harea.congr
  filter_upwards [ae_restrict_mem (measurableSet_Iio.prod measurableSet_Ioo)] with q hq
  have hS : S ∈ 𝓝 q := prod_mem_nhds univ_mem (Icc_mem_nhds hq.2.1 hq.2.2)
  rw [stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds hS,
    ← SmoothBundleForm.eval₂_apply]

end JainFirst.Floer.V4
