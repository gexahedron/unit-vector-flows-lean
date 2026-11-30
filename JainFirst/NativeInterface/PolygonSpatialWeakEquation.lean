module

public import JainFirst.NativeInterface.PolygonWeakValueTube
public import JainFirst.NativeInterface.PolygonEuclideanJetInverse
public import JainFirst.NativeInterface.PolygonSpatialSection

/-! Every zero of the actual completed section satisfies its local physical
weak equation, with the same value tube, both native derivative slots, and
compact source window. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V H M Z P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

local notation "W" => PolygonW1p S d F p
local notation "Jet" => (V × V × V)
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "ν" => polygonSurfaceMeasure S d

/-- On every compact physical interior window a completed zero has the
actual weak derivative and obeys the physical coordinate residual. -/
theorem polygonSpatialSection_zero_weakEquation_window (hS : S.Valid d)
    (Ω : Opens ℂ) (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) (hΩK : (Ω : Set ℂ) ⊆ K)
    (background : BoundedContinuousFunction αₛ Z)
    (read : W →L[ℝ] BoundedContinuousFunction αₛ Z)
    (window : Lp ℝ p ν) (χ : ℂ → ℝ)
    (hχ : (window : αₛ → ℝ) =ᵐ[ν] fun w ↦ S.weight w.val * χ w.val)
    {A : P × Z → Jet →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V} {U : Set (P × Z)}
    (hA : ContinuousOn A U) (hC : ContinuousOn C U) (b : W × P)
    (hb : b ∈ polygonSpatialRegion S d p F background read U)
    (hzero : polygonSpatialSection S d p F background read window A C U hA hC b = 0) :
    let ξ := T.valueAt b.1
    let D (w : ℂ) := (polygonEuclideanJetCoefficient S w (b.1.val w)).2
    HasWeakFDerivOn volume Ω ξ D ∧
      ∀ᵐ w ∂volume.restrict (Ω : Set ℂ), ∃ hw : w ∈ d.surface,
        A (b.2, background ⟨w, hw⟩ + read b.1 ⟨w, hw⟩)
          (ξ w, D w (S.first w), D w (S.second w)) +
        C (b.2, background ⟨w, hw⟩ + read b.1 ⟨w, hw⟩) (χ w) = 0 := by
  dsimp only
  refine ⟨T.valueAt_hasWeakFDeriv_window hS Ω hΩ hK hKd hΩK b.1, ?_⟩
  let value := T.valueAt b.1
  let D (w : ℂ) := (polygonEuclideanJetCoefficient S w (b.1.val w)).2
  let z (w : αₛ) := (b.2, background w + read b.1 w)
  have hPart := polygonSpatialSection_surface_ae S d p F background read window A C U hA hC b hb
  rw [hzero, map_zero] at hPart
  have hSub : ∀ᵐ w : αₛ ∂ν,
      ∀ hw : w.val ∈ d.surface,
        A (z ⟨w.val, hw⟩) (b.1.val w.val) + C (z ⟨w.val, hw⟩) (S.weight w.val * χ w.val) = 0 := by
    filter_upwards [hPart, hχ, Lp.coeFn_zero V p ν] with w hpart hchi hzeroPoint
    intro hw
    change A (z w) (b.1.val w.val) + C (z w) (S.weight w.val * χ w.val) = 0
    rw [← hchi, ← hpart, hzeroPoint]
    rfl
  have hNative : ∀ᵐ w ∂S.measure,
      ∀ hw : w ∈ d.surface, A (z ⟨w, hw⟩) (b.1.val w) +
        C (z ⟨w, hw⟩) (S.weight w * χ w) = 0 := by
    have hae : ae (S.measure.restrict d.surface) = ae S.measure :=
      congrArg ae (measure_restrict_polygonSurface S d)
    exact hae ▸ (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).2 hSub
  have hVol := polygonWindowVolume_absolutelyContinuous hS Ω hΩ
  filter_upwards [hVol.ae_le hNative, T.valueAt_ae_window hS Ω hΩ hK hKd hΩK b.1,
    ae_restrict_mem Ω.isOpen.measurableSet] with w hEq hValue hw
  have hwd := hΩK.trans hKd hw
  refine ⟨hwd, ?_⟩
  have hRaw : S.weight w • (value w, D w (S.first w), D w (S.second w)) = b.1.val w := by
    rw [show value w = _ from hValue]
    exact weightedSlots_polygonEuclideanJetCoefficient hS hwd _
  have hPos := (hS.2.2.2.2.2 w hwd).1.ne'
  change A (z ⟨w,hwd⟩) (value w, D w (S.first w), D w (S.second w)) +
    C (z ⟨w,hwd⟩) (χ w) = 0
  apply smul_right_injective V hPos
  dsimp only
  rw [smul_add, ← map_smul, hRaw, ← map_smul, smul_eq_mul, smul_zero]
  exact hEq hwd

end JainFirst.NativeInterface.PolygonValueTube
