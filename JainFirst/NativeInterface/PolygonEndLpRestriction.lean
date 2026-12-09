module

public import JainFirst.NativeInterface.PolygonEndValueBound
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Pullback along a genuine polygon strip-like end, using its cylindrical
area measure and extending by zero in the opposite part of the full strip. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer Floer.StripLikeEnd

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ordinary interior of the chosen signed half-strip. -/
def endInterior (i : Fin (n+1)) : Set (ℝ × ℝ) :=
  interior (endHalfStrip (decide (i = 0)))

theorem mem_endInterior_iff {i : Fin (n+1)} {q : ℝ × ℝ} :
    q ∈ endInterior i ↔ (if i = 0 then q.1 < 0 else 0 < q.1) ∧ q.2 ∈ Ioo 0 1 := by
  by_cases hi : i = 0 <;> simpa [endInterior,hi] using
    (mem_interior_endHalfStrip_iff (decide (i = 0)) q)

theorem endInterior_subset_openStrip (i : Fin (n+1)) : endInterior i ⊆ openStrip :=
  fun _ h ↦ (mem_endInterior_iff.mp h).2

/-- The literal image of the actual open end. -/
def endImage {i : Fin (n+1)} (a : StripLikeEnd d i) : Set ℂ :=
  a.complexFun '' coordinateInterior i

theorem isOpen_endImage {i : Fin (n+1)} (a : StripLikeEnd d i) : IsOpen (endImage a) :=
  a.isOpen_coordinateImage

/-- A measurable representative of the true end map on its open half-strip. -/
def endMeasurableMap {i : Fin (n+1)} (a : StripLikeEnd d i) (q : ℝ × ℝ) : ℂ :=
  a.measurableEndMap (Complex.measurableEquivRealProd.symm q)

theorem endMeasurableMap_eq {i : Fin (n+1)} (a : StripLikeEnd d i)
    {q : ℝ × ℝ} (hq : q ∈ endInterior i) : endMeasurableMap a q = a.toFun q := by
  have hq' : Complex.measurableEquivRealProd.symm q ∈ coordinateInterior i :=
    (mem_coordinateInterior_iff _).mpr (by simpa [endInterior] using hq)
  rw [endMeasurableMap, a.measurableEndMap_eq hq']
  rfl

/-- The given polygon area is exactly Lebesgue area in the open end coordinates. -/
theorem measurePreserving_endMeasurableMap (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    (i : Fin (n+1)) :
    MeasurePreserving (endMeasurableMap (D.endChart i))
      ((volume : Measure (ℝ × ℝ)).restrict (endInterior i))
      (S.measure.restrict (endImage (D.endChart i))) := by
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' coordinateInterior i = endInterior i := by
    ext q
    change Complex.measurableEquivRealProd.symm q ∈ coordinateInterior i ↔ _
    rw [mem_coordinateInterior_iff]
    rfl
  have h := (MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod).restrict_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (coordinateInterior i)
  rw [hpre] at h
  exact (measurePreserving_polygonEnd D hS hC i).comp h

variable (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hC : CylindricalOnEnds D S δ) (i : Fin (n+1))
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "U" => endInterior i
local notation "W" => endImage (D.endChart i)
local notation "e" => endMeasurableMap (D.endChart i)

/-- Bounded pullback of the literal polygon `L^p` field and full-strip zero extension. -/
def readEndLp : Lp V p S.measure →L[ℝ] Lp V p μ :=
  let pull := Lp.compMeasurePreservingₗᵢ (E := V) (p := p) ℝ (e)
    (measurePreserving_endMeasurableMap D hS hC i)
  let restrict := LpToLpRestrictCLM ℂ V ℝ S.measure p (W)
  let insert := extendByZeroLpₗᵢ (F := V) (p := p) ℝ (volume : Measure (ℝ × ℝ))
    (show IsOpen (U) from isOpen_interior).measurableSet.nullMeasurableSet (endInterior_subset_openStrip i)
  insert.toContinuousLinearMap.comp (pull.toContinuousLinearMap.comp restrict)

/-- The bounded pullback reads true end coordinates on the active half-strip. -/
theorem readEndLp_ae (v : Lp V p S.measure) :
    (readEndLp D hS hC i p v : ℝ × ℝ → V) =ᵐ[μ]
      (U).indicator (fun q ↦ v ((D.endChart i).toFun q)) := by
  let restrict := LpToLpRestrictCLM ℂ V ℝ S.measure p (W)
  let hMP := measurePreserving_endMeasurableMap D hS hC i
  let pull := Lp.compMeasurePreserving (e) hMP (restrict v)
  have hm : MeasurableSet (U) := isOpen_interior.measurableSet
  have hpull : ⇑pull =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (U)]
      fun q ↦ v ((D.endChart i).toFun q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (restrict v) hMP,
      hMP.quasiMeasurePreserving.tendsto_ae.eventually (LpToLpRestrictCLM_coeFn ℝ (W) v),
      ae_restrict_mem hm] with q hq hres hU
    exact hq.trans (hres.trans (congrArg v (endMeasurableMap_eq (D.endChart i) hU)))
  exact (coeFn_extendByZeroLpₗᵢ ℝ hm.nullMeasurableSet (endInterior_subset_openStrip i) pull).trans
    (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq₀ hm.nullMeasurableSet).1 hpull))

end JainFirst.NativeInterface.PolygonEndLocalization
