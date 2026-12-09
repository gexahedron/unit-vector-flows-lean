module

public import JainFirst.NativeInterface.PolygonWeakValueTube
public import JainFirst.NativeInterface.PolygonMeasureDensity
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! Local physical integrability holds all the way to each nonpunctured side.
The actual completed reader has the same weak derivative on the full disc interior. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}

local notation "W" => PolygonW1p S d F p
local notation "Jet" => (V × V × V)
local notation "PhysicalJet" => (V × (ℂ →L[ℝ] V))

/-- Original cylindrical area bounds ordinary area on every compact part of
    the punctured closed surface, including compact sets meeting a side. -/
theorem exists_polygonCompact_volume_le_smul (hS : S.Valid d) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    ∃ c : ℝ≥0∞, c ≠ (∞ : ℝ≥0∞) ∧ (volume : Measure ℂ).restrict K ≤ c • S.measure := by
  have hnull : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (0 : ℂ) 1 := ae_iff.2 (by
    simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hEq : K =ᵐ[(volume : Measure ℂ)] K ∩ Floer.openDisc := by
    filter_upwards [hnull] with z hz
    have hnb : ‖z - 0‖ ≠ 1 := by simpa only [mem_sphere, dist_eq_norm] using hz
    exact ⟨fun hk ↦ ⟨hk, show dist z 0 < 1 from
      lt_of_le_of_ne (hKd hk).1 (by simpa only [dist_eq_norm] using hnb)⟩, And.left⟩
  obtain ⟨c, hc, hcmp⟩ := exists_polygonCompact_measureComparison hS hK hKd
  refine ⟨c, hc, ?_⟩
  calc
    (volume : Measure ℂ).restrict K = ((volume : Measure ℂ).restrict Floer.openDisc).restrict K := by
      rw [Measure.restrict_restrict hK.isClosed.measurableSet]
      exact Measure.restrict_congr_set hEq
    _ ≤ c • S.measure.restrict K := hcmp
    _ ≤ c • S.measure := by
      intro A
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self A) _

/-- Both genuine Euclidean jet slots have the local integrability of the
original completion even in compact windows reaching the actual sides. -/
theorem polygonW1p_memLpLoc_physicalJet (hS : S.Valid d) (v : W) :
    MemLpLoc p d.surface (fun w ↦ polygonEuclideanJetCoefficient S w (v.val w)) := by
  apply memLpLoc_iff.2
  intro K hKd hK
  obtain ⟨c, hc, hcmp⟩ := exists_polygonCompact_volume_le_smul hS hK hKd
  let B : ℂ → Jet →L[ℝ] PhysicalJet := polygonEuclideanJetCoefficient S
  have hB : ContinuousOn B K := (contDiffOn_polygonEuclideanJetCoefficient (V := V) hS).continuousOn.mono hKd
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := B) hB
  have hraw : MemLp (v.val : ℂ → Jet) p (volume.restrict K) := (Lp.memLp v.val).of_measure_le_smul hc hcmp
  have hBM : AEStronglyMeasurable B (volume.restrict K) :=
    hB.aestronglyMeasurable hK.isClosed.measurableSet
  have happ : Continuous (fun q : (Jet →L[ℝ] PhysicalJet) × Jet ↦ q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (hraw.const_smul C).of_le (happ.comp_aestronglyMeasurable (hBM.prodMk hraw.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with w hw
  rw [Pi.smul_apply, norm_smul]
  exact ((B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hC w hw).trans (le_abs_self _))
    (norm_nonneg _))

section ValueTube

open scoped BoundedContinuousFunction

variable [CompleteSpace V] {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] (T : PolygonValueTube (I := I) (M := M) d S F p)

namespace PolygonValueTube

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The genuine reader is continuous on the whole punctured closed surface. -/
theorem continuousOn_valueAt (v : W) : ContinuousOn (T.valueAt v) d.surface := by
  apply continuousOn_iff_continuous_domRestrict.2
  convert (T.read v).continuous using 1
  ext w
  exact T.valueAt_eq w.property v

/-- Every completed value has the genuine weak derivative throughout the
actual disc interior. -/
theorem valueAt_hasWeakFDeriv_openDisc (hS : S.Valid d) (v : W) :
    HasWeakFDerivOn volume ⟨Floer.openDisc, isOpen_ball⟩ (T.valueAt v)
      (fun w ↦ (polygonEuclideanJetCoefficient S w (v.val w)).2) := by
  apply hasWeakFDerivOn_iff_locally.2
  intro w hw
  obtain ⟨r, hr, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hw)
  exact ⟨⟨ball w r, isOpen_ball⟩, mem_ball_self hr, T.valueAt_hasWeakFDeriv_window hS
    ⟨ball w r, isOpen_ball⟩ (ball_subset_closedBall.trans hR) (isCompact_closedBall _ _)
    (hR.trans (DiscBoundaryExpansion.openDisc_subset_surface d)) ball_subset_closedBall v⟩

end PolygonValueTube

end ValueTube

end JainFirst.NativeInterface
