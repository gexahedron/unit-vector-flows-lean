module

public import JainFirst.NativeInterface.PolygonSpatialWeakEquation
public import JainFirst.NativeInterface.PolygonWeakGlobalJet
public import JainFirst.NativeInterface.PolygonInteriorAE

/-! The original completed equation determines its actual weak residual
throughout the marked disc, with its compact source window. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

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

/-- Every regional completed zero satisfies the exact two-slot weak equation
in the original marked disc, including the true compact window term. -/
theorem polygonSpatialSection_zero_weakEquation_openDisc (hS : S.Valid d)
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
    HasWeakFDerivOn volume ⟨Floer.openDisc, isOpen_ball⟩ ξ D ∧
      ∀ᵐ w ∂(volume : Measure ℂ).restrict Floer.openDisc, ∃ hw : w ∈ d.surface,
        A (b.2, background ⟨w, hw⟩ + read b.1 ⟨w, hw⟩)
          (ξ w, D w (S.first w), D w (S.second w)) +
        C (b.2, background ⟨w, hw⟩ + read b.1 ⟨w, hw⟩) (χ w) = 0 := by
  refine ⟨T.valueAt_hasWeakFDeriv_openDisc hS b.1, ?_⟩
  apply polygonOpenDisc_ae_of_ball_windows
  intro r hr
  let Ω : Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  have hK : closedBall (0 : ℂ) r ⊆ Floer.openDisc := closedBall_subset_ball hr
  exact (T.polygonSpatialSection_zero_weakEquation_window hS Ω (ball_subset_closedBall.trans hK)
    (isCompact_closedBall _ _) (hK.trans (DiscBoundaryExpansion.openDisc_subset_surface d))
    ball_subset_closedBall background read window χ hχ hA hC b hb hzero).2

end JainFirst.NativeInterface.PolygonValueTube
