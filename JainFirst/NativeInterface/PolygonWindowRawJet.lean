module

public import JainFirst.NativeInterface.PolygonEuclideanJet
public import JainFirst.NativeInterface.PolygonCompactNormComparison
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-! The literal weighted raw polygon jet restricts continuously to its
true Euclidean value and derivative on every compact physical window. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Jet" => (V × V × V)
local notation "EulerJet" => (V × (ℂ →L[ℝ] V))

/-- A compact physical window reads the existing weighted jet continuously
in the local Euclidean product norm. -/
theorem exists_polygonWindowRawJet (hS : S.Valid d) (Ω : Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) (hΩK : (Ω : Set ℂ) ⊆ K) :
    ∃ J : Lp Jet p S.measure →L[ℝ] Lp EulerJet p (volume.restrict (Ω : Set ℂ)),
      ∀ v : Lp Jet p S.measure, J v =ᵐ[volume.restrict (Ω : Set ℂ)]
        fun w ↦ polygonEuclideanJetCoefficient S w (v w) := by
  obtain ⟨c, hc, hcmp⟩ := exists_polygonCompact_measureComparison hS hK hKd
  have hμ : (volume : Measure ℂ).restrict Ω ≤ c • S.measure := by
    calc
      _ ≤ ((volume : Measure ℂ).restrict Floer.openDisc).restrict K := by
        rw [Measure.restrict_restrict hK.isClosed.measurableSet]
        exact Measure.restrict_mono (subset_inter hΩK hΩ) le_rfl
      _ ≤ c • S.measure.restrict K := hcmp
      _ ≤ c • S.measure := by
        intro A
        simp only [smul_apply, smul_eq_mul]
        exact mul_le_mul_right (Measure.restrict_le_self A) _
  let B : ℂ → Jet →L[ℝ] EulerJet := polygonEuclideanJetCoefficient S
  have hC : ContinuousOn B d.surface := (contDiffOn_polygonEuclideanJetCoefficient (V := V) hS).continuousOn
  obtain ⟨C, hBd⟩ := hK.exists_bound_of_continuousOn (f := B) (hC.mono hKd)
  have hB : MemLp B (∞ : ℝ≥0∞) (volume.restrict (Ω : Set ℂ)) := by
    have hMeas : AEStronglyMeasurable B ((volume : Measure ℂ).restrict (Ω : Set ℂ)) :=
      (hC.mono (hΩK.trans hKd)).aestronglyMeasurable Ω.isOpen.measurableSet
    refine memLp_top_of_bound (f := B) hMeas C ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz using hBd z (hΩK hz)
  let restrictRaw : Lp Jet p S.measure →L[ℝ] Lp Jet p (volume.restrict (Ω : Set ℂ)) :=
    Lp.LpToLpOfMeasureLeSMul hc hμ
  let BC : Lp (Jet →L[ℝ] EulerJet) ∞ (volume.restrict (Ω : Set ℂ)) := hB.toLp B
  have hBC : (BC : ℂ → Jet →L[ℝ] EulerJet) =ᵐ[volume.restrict (Ω : Set ℂ)] B :=
    hB.coeFn_toLp
  let mul := Lp.operatorMultiplication (𝕜 := ℝ) p BC
  refine ⟨mul.comp restrictRaw, fun v ↦ ?_⟩
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ v, hBC,
    Lp.operatorMultiplication_ae BC (restrictRaw v)] with w hr hb hm
  change mul (restrictRaw v) w = _
  rw [show mul (restrictRaw v) w = BC w (restrictRaw v w) from hm, show BC w = B w from hb, hr]

end JainFirst.NativeInterface
