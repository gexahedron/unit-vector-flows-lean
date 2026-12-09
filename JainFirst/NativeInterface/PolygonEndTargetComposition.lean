module

public import JainFirst.NativeInterface.PolygonEndLpComposition

/-! Exact target reconstruction with bounded fibre fields on a genuine end. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hC : CylindricalOnEnds D S δ) (i : Fin (n + 1))
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (Γ : ℂ → ℝ × ℝ) (hΓ : ContinuousOn Γ (endImage (D.endChart i)))
  (hInv : ∀ q ∈ endInterior i, Γ ((D.endChart i).toFun q) = q)

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "U" => endInterior i
local notation "Env" => endImage (D.endChart i)

/-- Both target fibre changes compose on the original polygon measure,
with zero outside the actual open end. -/
theorem writeEndLp_readEndLp_fibre_ae
    (A : Lp (V →L[ℝ] W) ∞ μ) (B : Lp (W →L[ℝ] V) ∞ μ)
    (v : Lp V p S.measure) :
    (writeEndLp D hS hC i p Γ hΓ hInv
      (Lp.operatorMultiplication p B
        (Lp.operatorMultiplication p A (readEndLp D hS hC i p v))) : ℂ → V)
      =ᵐ[S.measure] (Env).indicator (fun z ↦ B (Γ z) (A (Γ z) (v z))) := by
  let read := readEndLp D hS hC i p v
  let middle := Lp.operatorMultiplication p A read
  let inner := Lp.operatorMultiplication p B middle
  have hInner : inner =ᵐ[μ] (U).indicator
      (fun q ↦ B q (A q (v ((D.endChart i).toFun q)))) := by
    filter_upwards [Lp.operatorMultiplication_ae B middle,
      Lp.operatorMultiplication_ae A read, readEndLp_ae D hS hC i p v]
      with q hB hA hRead
    change inner q = _ at hB
    change middle q = _ at hA
    change read q = _ at hRead
    rw [hB, hA, hRead]
    by_cases hq : q ∈ (U)
    · rw [indicator_of_mem hq, indicator_of_mem hq]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, map_zero, map_zero]
  have hMeasures : (volume : Measure (ℝ × ℝ)).restrict (U) ≤ μ :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hMP := measurePreserving_endInverse D hS hC i Γ hΓ hInv
  have hOn : (fun z ↦ inner (Γ z)) =ᵐ[S.measure.restrict (Env)]
      fun z ↦ B (Γ z) (A (Γ z) (v z)) := by
    filter_upwards [hMP.quasiMeasurePreserving.tendsto_ae.eventually
        (hInner.filter_mono (ae_mono hMeasures)),
      ae_restrict_mem (isOpen_endImage (D.endChart i)).measurableSet] with z hz hEnv
    obtain ⟨hΓU, hBack⟩ := endInterior_mem_of_endImage (D.endChart i) Γ hInv hEnv
    rw [indicator_of_mem hEnv, indicator_of_mem hΓU, hBack] at hz
    exact hz
  exact (writeEndLp_ae D hS hC i p Γ hΓ hInv inner).trans
    ((ae_eq_restrict_iff_indicator_ae_eq₀
      (isOpen_endImage (D.endChart i)).measurableSet.nullMeasurableSet).1 hOn)

end JainFirst.NativeInterface.PolygonEndLocalization
