module

public import JainFirst.NativeInterface.PolygonEndSobolevInsertion

/-! The actual end source maps compose by their physical fibre maps,
in the value slot of the original weighted polygon completion. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer V2 V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (R : AffineEndRadii d hn) (i : Fin (n + 1))
  (hEnd : EqOn (D.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0))))
  (hS : S.Valid d) (hC : CylindricalOnEnds D S δ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (F : Fin (n + 1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "a" => D.endChart i
local notation "Γ" => R.chartCoordinate i
local notation "U" => endInterior i
local notation "Env" => endImage (a)

/-- Exact first-slot composition of the constructed restriction and insertion.
Both fibre fields include their actual seam cutoffs. -/
theorem writeEndW1p_readEndW1p_value_ae
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip)
    (aBound : ℝ) (haBound : ∀ q ∈ openStrip, ‖A q‖ + ‖fderiv ℝ A q‖ ≤ aBound)
    {rA : ℝ} (hrA : 0 < rA)
    (hAZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ rA → A q = 0)
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip)
    (bBound : ℝ) (hbBound : ∀ q ∈ openStrip, ‖B q‖ + ‖fderiv ℝ B q‖ ≤ bBound)
    {rB : ℝ} (hrB : 0 < rB)
    (hBZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ rB → B q = 0)
    (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      (a).toFun (s, if b then 1 else 0) ∈ d.side (side b))
    (hAPlane : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      MapsTo (A (s, if b then 1 else 0))
        (F (side b) ((a).toFun (s, if b then 1 else 0))) (Q b s))
    (hBPlane : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      MapsTo (B (s, if b then 1 else 0))
        (Q b s) (F (side b) ((a).toFun (s, if b then 1 else 0))))
    (v : PolygonW1p S d F p) :
    (fun z ↦ ((writeEndW1p D R i hEnd hS hC p F Q B hB bBound hbBound hrB hBZero
      side hSide hBPlane (readEndW1p D i hS hC p F Q A hA aBound haBound hrA hAZero
        side hSide hAPlane v)).val z).1) =ᵐ[S.measure]
      (Env).indicator (fun z ↦ B ((Γ) z) (A ((Γ) z) (v.val z).1)) := by
  let read := readEndW1p D i hS hC p F Q A hA aBound haBound hrA hAZero
    side hSide hAPlane
  let write := writeEndW1p D R i hEnd hS hC p F Q B hB bBound hbBound hrB hBZero
    side hSide hBPlane
  have hΓ : ContinuousOn (Γ) (Env) := fun z hz ↦
    (R.chartCoordinate_contDiffAt i
      (DiscBoundaryExpansion.openDisc_subset_surface d (endImage_subset_openDisc (a) hz))).continuousAt.continuousWithinAt
  have hInv : ∀ q ∈ (U), (Γ) ((a).toFun q) = q := by
    intro q hq
    rw [hEnd (interior_subset (show q ∈ interior (endHalfStrip (decide (i = 0))) from hq))]
    exact R.chartCoordinate_chart i
      (Ioo_subset_Icc_self ((mem_endInterior_iff_signedEndLength i).1 hq).2)
  have hMP := measurePreserving_endInverse D hS hC i (Γ) hΓ hInv
  have hMeasures : (volume : Measure Point).restrict (U) ≤ μ :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hRead := (readEndW1p_ae D i hS hC p F Q A hA aBound haBound hrA hAZero
    side hSide hAPlane v).filter_mono (ae_mono hMeasures)
  have hOn : (fun z ↦ B ((Γ) z) (((read v).val ((Γ) z)).1)) =ᵐ[S.measure.restrict (Env)]
      fun z ↦ B ((Γ) z) (A ((Γ) z) (v.val z).1) := by
    filter_upwards [hMP.quasiMeasurePreserving.tendsto_ae.eventually hRead,
      ae_restrict_mem (isOpen_endImage (a)).measurableSet] with z hz hEnv
    obtain ⟨hΓU, hBack⟩ := endInterior_mem_of_endImage (a) (Γ) hInv hEnv
    rw [indicator_of_mem hEnv, indicator_of_mem hΓU, hBack] at hz
    exact congrArg (fun j : W × W × W ↦ B ((Γ) z) j.1) hz
  have hInd := (ae_eq_restrict_iff_indicator_ae_eq₀
    (isOpen_endImage (a)).measurableSet.nullMeasurableSet).1 hOn
  filter_upwards [writeEndW1p_ae D R i hEnd hS hC p F Q B hB bBound hbBound hrB hBZero
    side hSide hBPlane (read v), hInd] with z hw hi
  change ((write (read v)).val z).1 = _
  rw [hw]
  by_cases hz : z ∈ (Env)
  · simpa only [indicator_of_mem hz] using hi
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    rfl

end JainFirst.NativeInterface.PolygonEndLocalization
