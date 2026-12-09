module

public import JainFirst.NativeInterface.PolygonEndLpRestriction
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Insertion of a full-strip `L^p` field on the original polygon by the
cylindrical measure and the inverse of the genuine end chart. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer Floer.StripLikeEnd

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The same actual open end image, now written in the two real coordinates. -/
theorem endImage_eq_image {i : Fin (n+1)} (a : StripLikeEnd d i) :
    endImage a = a.toFun '' endInterior i := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(w.re,w.im),(mem_coordinateInterior_iff w).1 hw,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨Complex.measurableEquivRealProd.symm q,
      (mem_coordinateInterior_iff _).2 (by simpa [endInterior] using hq),rfl⟩

theorem endImage_subset_openDisc {i : Fin (n+1)} (a : StripLikeEnd d i) :
    endImage a ⊆ openDisc := by
  rw [endImage_eq_image]
  rintro _ ⟨q,hq,rfl⟩
  exact a.mapsTo_interior q (show q ∈ interior (endHalfStrip (decide (i=0))) from hq)

theorem endInterior_mem_of_endImage {i : Fin (n+1)} (a : StripLikeEnd d i)
    (g : ℂ → Point) (hInv : ∀ q ∈ endInterior i, g (a.toFun q) = q)
    {z : ℂ} (hz : z ∈ endImage a) : g z ∈ endInterior i ∧ a.toFun (g z) = z := by
  rw [endImage_eq_image] at hz
  obtain ⟨q,hq,rfl⟩ := hz
  rw [hInv q hq]
  exact ⟨hq,rfl⟩

variable (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hC : CylindricalOnEnds D S δ) (i : Fin (n+1))

local notation "a" => (D.endChart i)
local notation "U" => endInterior i
local notation "W" => endImage (a)

include hS hC in
theorem measurePreserving_endInverse (g : ℂ → Point) (hg : ContinuousOn g (W))
    (hInv : ∀ q ∈ (U), g ((a).toFun q) = q) :
    MeasurePreserving ((W).indicator g) (S.measure.restrict (W))
      ((volume : Measure Point).restrict (U)) := by
  classical
  have hM : Measurable ((W).indicator g) :=
    hg.measurable_piecewise continuousOn_const (isOpen_endImage (a)).measurableSet
  have hE := measurePreserving_endMeasurableMap D hS hC i
  have hEq : (W).indicator g ∘ endMeasurableMap (a) =ᵐ[(volume : Measure Point).restrict (U)] id := by
    filter_upwards [ae_restrict_mem (show IsOpen (U) from isOpen_interior).measurableSet] with q hq
    rw [Function.comp_apply,endMeasurableMap_eq (a) hq,
      indicator_of_mem (by rw [endImage_eq_image]; exact mem_image_of_mem _ hq),hInv q hq]
    rfl
  refine ⟨hM,?_⟩
  rw [← hE.map_eq,Measure.map_map hM hE.measurable,Measure.map_congr hEq,Measure.map_id]

theorem restrict_strip_eq (i : Fin (n+1)) :
    (ν).restrict (endInterior i) = (volume : Measure Point).restrict (endInterior i) :=
  Measure.restrict_restrict_of_subset (endInterior_subset_openStrip i)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Bounded insertion by the actual inverse, with zero extension to the
original polygon measure. -/
def writeEndLp (g : ℂ → Point) (hg : ContinuousOn g (W))
    (hInv : ∀ q ∈ (U), g ((a).toFun q) = q) : Lp V p ν →L[ℝ] Lp V p S.measure :=
  let restrict := LpToLpRestrictCLM Point V ℝ ν p (U)
  let E := castLpₗᵢ (𝕜 := ℝ) (E := V) (p := p) (restrict_strip_eq i)
  let copy := Lp.compMeasurePreservingₗᵢ (E := V) (p := p) ℝ ((W).indicator g)
    (measurePreserving_endInverse D hS hC i g hg hInv)
  let insert := extendByZeroLpₗᵢ (F := V) (p := p) ℝ S.measure
    (isOpen_endImage (a)).measurableSet.nullMeasurableSet (subset_univ (W))
  let E' := castLpₗᵢ (𝕜 := ℝ) (E := V) (p := p) (Measure.restrict_univ (μ := S.measure))
  E'.toLinearIsometry.toContinuousLinearMap.comp (insert.toContinuousLinearMap.comp
    (copy.toContinuousLinearMap.comp (E.toLinearIsometry.toContinuousLinearMap.comp restrict)))

/-- Insertion agrees with the inverse of the true end map and vanishes off the open collar. -/
theorem writeEndLp_ae (g : ℂ → Point) (hg : ContinuousOn g (W))
    (hInv : ∀ q ∈ (U), g ((a).toFun q) = q) (v : Lp V p ν) :
    (writeEndLp D hS hC i p g hg hInv v : ℂ → V) =ᵐ[S.measure]
      (W).indicator (fun z ↦ v (g z)) := by
  let restrict := LpToLpRestrictCLM Point V ℝ ν p (U)
  let E := castLpₗᵢ (𝕜 := ℝ) (E := V) (p := p) (restrict_strip_eq i)
  let hMP := measurePreserving_endInverse D hS hC i g hg hInv
  let copy := Lp.compMeasurePreserving ((W).indicator g) hMP (E (restrict v))
  have hEq : ⇑(E (restrict v)) =ᵐ[(volume : Measure Point).restrict (U)] v := by
    have hA := ae_mono (le_of_eq (restrict_strip_eq i).symm)
    filter_upwards [(LpToLpRestrictCLM_coeFn ℝ (U) v).filter_mono hA] with q hq
    exact (coeFn_castLpₗᵢ (𝕜 := ℝ) (restrict_strip_eq i) (restrict v) q).trans hq
  have hm := (isOpen_endImage (a)).measurableSet
  have hCopy : ⇑copy =ᵐ[S.measure.restrict (W)] fun z ↦ v (g z) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (E (restrict v)) hMP,
      hMP.quasiMeasurePreserving.tendsto_ae.eventually hEq,ae_restrict_mem hm] with z hz hv hW
    rw [Function.comp_apply,indicator_of_mem hW] at hz
    rw [indicator_of_mem hW] at hv
    exact hz.trans hv
  have hIns := coeFn_extendByZeroLpₗᵢ ℝ (t := (univ : Set ℂ)) hm.nullMeasurableSet (subset_univ _) copy
  have hOn : (writeEndLp D hS hC i p g hg hInv v : ℂ → V) =ᵐ[S.measure]
      (W).indicator (⇑copy) := by
    filter_upwards [ae_imp_of_ae_restrict hIns] with z hz
    change castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := S.measure))
      (extendByZeroLpₗᵢ ℝ S.measure hm.nullMeasurableSet (subset_univ _) copy) z = _
    rw [coeFn_castLpₗᵢ]
    exact hz (mem_univ _)
  exact Filter.EventuallyEq.trans hOn ((ae_eq_restrict_iff_indicator_ae_eq₀ hm.nullMeasurableSet).1 hCopy)

end JainFirst.NativeInterface.PolygonEndLocalization
