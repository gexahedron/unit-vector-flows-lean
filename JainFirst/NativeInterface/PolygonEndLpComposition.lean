module

public import JainFirst.NativeInterface.PolygonEndLpInsertion

/-! Exact compositions of the actual polygon end restriction and insertion. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hC : CylindricalOnEnds D S δ) (i : Fin (n + 1))
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (Γ : ℂ → ℝ × ℝ) (hΓ : ContinuousOn Γ (endImage (D.endChart i)))
  (hInv : ∀ q ∈ endInterior i, Γ ((D.endChart i).toFun q) = q)

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "U" => endInterior i
local notation "W" => endImage (D.endChart i)

/-- Reading and reinserting a field is exactly restriction to the true
physical end image, in the original polygon measure. -/
theorem writeEndLp_readEndLp_ae (v : Lp V p S.measure) :
    (writeEndLp D hS hC i p Γ hΓ hInv (readEndLp D hS hC i p v) : ℂ → V) =ᵐ[S.measure]
      (W).indicator v := by
  have hMeasures : (volume : Measure (ℝ × ℝ)).restrict (U) ≤ μ :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hMP := measurePreserving_endInverse D hS hC i Γ hΓ hInv
  have hRead := (readEndLp_ae D hS hC i p v).filter_mono (ae_mono hMeasures)
  have hOn : (fun z ↦ readEndLp D hS hC i p v (Γ z)) =ᵐ[S.measure.restrict (W)] v := by
    filter_upwards [hMP.quasiMeasurePreserving.tendsto_ae.eventually hRead,
      ae_restrict_mem (isOpen_endImage (D.endChart i)).measurableSet] with z hz hW
    obtain ⟨hΓU, hBack⟩ := endInterior_mem_of_endImage (D.endChart i) Γ hInv hW
    rw [indicator_of_mem hW, indicator_of_mem hΓU, hBack] at hz
    exact hz
  exact (writeEndLp_ae D hS hC i p Γ hΓ hInv (readEndLp D hS hC i p v)).trans
    ((ae_eq_restrict_iff_indicator_ae_eq₀
      (isOpen_endImage (D.endChart i)).measurableSet.nullMeasurableSet).1 hOn)

/-- Reinserting and reading a strip field is exactly its active half-strip
restriction, in the original full-strip measure. -/
theorem readEndLp_writeEndLp_ae (v : Lp V p μ) :
    (readEndLp D hS hC i p (writeEndLp D hS hC i p Γ hΓ hInv v) : ℝ × ℝ → V) =ᵐ[μ]
      (U).indicator v := by
  have hMP := measurePreserving_endMeasurableMap D hS hC i
  have hWrite := ae_restrict_of_ae (s := W) (writeEndLp_ae D hS hC i p Γ hΓ hInv v)
  have hOn : (fun q ↦ writeEndLp D hS hC i p Γ hΓ hInv v ((D.endChart i).toFun q))
      =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (U)] v := by
    filter_upwards [hMP.quasiMeasurePreserving.tendsto_ae.eventually hWrite,
      ae_restrict_mem (show IsOpen (U) from isOpen_interior).measurableSet] with q hq hU
    have hW : (D.endChart i).toFun q ∈ (W) := by
      rw [endImage_eq_image]
      exact mem_image_of_mem _ hU
    rw [endMeasurableMap_eq (D.endChart i) hU, indicator_of_mem hW, hInv q hU] at hq
    exact hq
  exact (readEndLp_ae D hS hC i p (writeEndLp D hS hC i p Γ hΓ hInv v)).trans
    (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq₀
      (show IsOpen (U) from isOpen_interior).measurableSet.nullMeasurableSet).1 hOn))

end JainFirst.NativeInterface.PolygonEndLocalization
