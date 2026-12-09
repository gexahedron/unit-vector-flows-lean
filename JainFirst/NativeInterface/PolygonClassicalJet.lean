module

public import JainFirst.NativeInterface.PolygonWeakGlobalJet
public import JainFirst.NativeInterface.PolygonEuclideanJetInverse
public import JainFirst.NativeInterface.PolygonInteriorAE
import all JainFirst.NativeInterface.PolygonValueTube

/-! Once the completed polygon value is smooth, the original state is
the literal weighted first jet of that actual value. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

local notation "W" => PolygonW1p S d F p
local notation "ν" => Measure.restrict (volume : Measure ℂ) Floer.openDisc

omit [CompleteSpace V] in
theorem valueAt_ae_openDisc (hS : S.Valid d) (v : W) : T.valueAt v =ᵐ[ν] fun w ↦
    (polygonEuclideanJetCoefficient S w (v.val w)).1 := by
  apply polygonOpenDisc_ae_of_ball_windows
  intro r hr
  have hK : closedBall (0 : ℂ) r ⊆ Floer.openDisc := closedBall_subset_ball hr
  exact T.valueAt_ae_window hS ⟨ball 0 r,isOpen_ball⟩ (ball_subset_closedBall.trans hK)
    (isCompact_closedBall _ _) (hK.trans (DiscBoundaryExpansion.openDisc_subset_surface d))
    ball_subset_closedBall v

theorem valueAt_rawJet_of_contDiffOn (hS : S.Valid d) (v : W)
    (hv : ContDiffOn ℝ ∞ (T.valueAt v) d.surface) :
    (v.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d (T.valueAt v) := by
  have hI : ContDiffOn ℝ 1 (T.valueAt v) ((⟨Floer.openDisc,isOpen_ball⟩ : Opens ℂ) : Set ℂ) :=
    (hv.of_le (by simp)).mono (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hD : (fun w ↦ (polygonEuclideanJetCoefficient S w (v.val w)).2) =ᵐ[ν]
      fderiv ℝ (T.valueAt v) :=
    (T.valueAt_hasWeakFDeriv_openDisc hS v).ae_eq hI.hasWeakFDerivOn_fderiv
  have hμ := polygonMeasure_absolutelyContinuous_disc S
  filter_upwards [hμ.ae_eq (T.valueAt_ae_openDisc hS v), hμ.ae_eq hD,ae_mem_polygonOpenDisc S]
    with w hw hDw hOpen
  have hws := DiscBoundaryExpansion.openDisc_subset_surface d hOpen
  have hN : d.surface ∈ 𝓝 w := Filter.mem_of_superset (isOpen_ball.mem_nhds hOpen)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  unfold weightedJet
  rw [fderivWithin_of_mem_nhds hN,hw,← hDw]
  exact (weightedSlots_polygonEuclideanJetCoefficient hS hws (v.val w)).symm

theorem mem_core_of_valueAt_contDiffOn (hS : S.Valid d) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {b : W × P}
    (hb : b ∈ T.region U) (hξ : ContDiffOn ℝ ∞ (T.valueAt b.1) d.surface) : b ∈ T.core U := by
  refine ⟨hb,⟨⟨?_,?_⟩,mem_univ _⟩⟩
  · exact ⟨(T.valueAt b.1,b.1),hξ,T.valueAt_rawJet_of_contDiffOn hS b.1 hξ⟩
  · rfl

end JainFirst.NativeInterface.PolygonValueTube
