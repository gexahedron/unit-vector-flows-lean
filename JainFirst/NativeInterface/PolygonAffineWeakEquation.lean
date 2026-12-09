module

public import JainFirst.NativeInterface.PolygonAffineJointDerivative
public import JainFirst.NativeInterface.PolygonSpatialWeakEquationDisc
import all JainFirst.NativeInterface.PolygonSurfaceLp

/-! A zero of the genuinely affine completed equation has the original
physical weak derivative and the complete two-slot equation. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2200000

variable {V H M Z P Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

local notation "W" => PolygonW1p S d F p
local notation "Jet" => (V × V × V)
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "ν" => polygonSurfaceMeasure S d

theorem polygonAffineParameterSection_zero_weakEquation_openDisc (hS : S.Valid d)
    (background : BoundedContinuousFunction αₛ Z)
    (read : W →L[ℝ] BoundedContinuousFunction αₛ Z)
    (window : Lp ℝ p ν) (χ : ℂ → ℝ)
    (hχ : (window : αₛ → ℝ) =ᵐ[ν] fun w ↦ S.weight w.val * χ w.val)
    {A : P × Z → Jet →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V}
    {B : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × Z)}
    (hA : ContinuousOn A U) (hC : ContinuousOn C U) (hB : ContinuousOn B U)
    (a : Y) (b : W × P) (hb : b ∈ polygonSpatialRegion S d p F background read U)
    (hzero : polygonAffineParameterSection S d p F background read window hB
      (polygonSpatialSection S d p F background read window A C U hA hC) (a,b) = 0) :
    let ξ := T.valueAt b.1
    let D (w : ℂ) := (polygonEuclideanJetCoefficient S w (b.1.val w)).2
    HasWeakFDerivOn volume ⟨Floer.openDisc, isOpen_ball⟩ ξ D ∧
      ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc, ∃ hw : w ∈ d.surface,
        let z := (b.2, background ⟨w, hw⟩ + read b.1 ⟨w, hw⟩)
        A z (ξ w, D w (S.first w), D w (S.second w)) + C z (χ w) + B z a (χ w) = 0 := by
  dsimp only
  refine ⟨T.valueAt_hasWeakFDeriv_openDisc hS b.1, ?_⟩
  let ξ := T.valueAt b.1
  let D (w : ℂ) := (polygonEuclideanJetCoefficient S w (b.1.val w)).2
  let z (w : αₛ) := (b.2, background w + read b.1 w)
  let base := polygonSpatialSection S d p F background read window A C U hA hC
  have hAffine := polygonAffineParameterSection_surface_ae S d p F background read window hB base a b hb
  rw [hzero,map_zero] at hAffine
  have hBase := polygonSpatialSection_surface_ae S d p F background read window A C U hA hC b hb
  have hSub : ∀ᵐ w : αₛ ∂ν, ∀ hw : w.val ∈ d.surface,
      A (z ⟨w.val, hw⟩) (b.1.val w.val) + C (z ⟨w.val, hw⟩) (S.weight w.val * χ w.val) +
        B (z ⟨w.val, hw⟩) a (S.weight w.val * χ w.val) = 0 := by
    filter_upwards [hAffine,hBase,hχ,Lp.coeFn_zero V p ν] with w ha hc hwin hz
    intro hw
    change A (z w) (b.1.val w.val) + C (z w) (S.weight w.val * χ w.val) +
      B (z w) a (S.weight w.val * χ w.val) = 0
    rw [← hwin, ← hc, ← ha, hz]
    rfl
  have hNative : ∀ᵐ w ∂S.measure, ∀ hw : w ∈ d.surface, A (z ⟨w,hw⟩) (b.1.val w) +
      C (z ⟨w,hw⟩) (S.weight w * χ w) + B (z ⟨w,hw⟩) a (S.weight w * χ w) = 0 := by
    have hae := congrArg ae (measure_restrict_polygonSurface S d)
    exact hae ▸ (ae_restrict_iff_subtype (measurableSet_polygonSurface d)).2 hSub
  have hValue : ξ =ᵐ[(volume : Measure ℂ).restrict Floer.openDisc] fun w ↦
      (polygonEuclideanJetCoefficient S w (b.1.val w)).1 := by
    apply polygonOpenDisc_ae_of_ball_windows
    intro r hr
    have hK : closedBall (0 : ℂ) r ⊆ Floer.openDisc := closedBall_subset_ball hr
    exact T.valueAt_ae_window hS ⟨ball 0 r,isOpen_ball⟩ (ball_subset_closedBall.trans hK)
      (isCompact_closedBall _ _) (hK.trans (DiscBoundaryExpansion.openDisc_subset_surface d)) ball_subset_closedBall b.1
  have hVol := polygonWindowVolume_absolutelyContinuous hS ⟨Floer.openDisc,isOpen_ball⟩ subset_rfl
  filter_upwards [hVol.ae_le hNative,hValue,ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet Floer.openDisc)]
    with w hEq hv hw
  have hwd := DiscBoundaryExpansion.openDisc_subset_surface d hw
  refine ⟨hwd,?_⟩
  have hRaw : S.weight w • (ξ w,D w (S.first w),D w (S.second w)) = b.1.val w := by
    rw [hv]
    exact weightedSlots_polygonEuclideanJetCoefficient hS hwd _
  have hPos := (hS.2.2.2.2.2 w hwd).1.ne'
  change A (z ⟨w,hwd⟩) (ξ w,D w (S.first w),D w (S.second w)) +
    C (z ⟨w,hwd⟩) (χ w) + B (z ⟨w,hwd⟩) a (χ w) = 0
  apply smul_right_injective V hPos
  dsimp only
  rw [smul_add,smul_add,← (A _).map_smul,hRaw,← (C _).map_smul,← (B _ a).map_smul,smul_eq_mul,smul_zero]
  exact hEq hwd

end JainFirst.NativeInterface.PolygonValueTube
