module

public import JainFirst.NativeInterface.PolygonSourceFrame
public import JainFirst.NativeInterface.PolygonWeightedWindow
import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import Mathlib.MeasureTheory.Measure.WithDensity

/-! On a compact subset of the punctured surface the unweighted Euclidean
first jet is dominated by the literal cylindrical polygon norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ} {d : Domain n} {S : SobolevData} {K : Set ℂ}

private theorem exists_positive_compact_lower {f : ℂ → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ f x := by
  by_cases h : K.Nonempty
  · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn h hf
    exact ⟨f w, hp w hw, fun _ hx ↦ hmin hx⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ (h ⟨x, hx⟩).elim⟩

/-- Lebesgue measure on a compact window is dominated by a finite multiple
of the actual weighted polygon source measure. -/
theorem exists_polygonCompact_measureComparison (hS : S.Valid d)
    (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ((volume : Measure ℂ).restrict Floer.openDisc).restrict K ≤ C • S.measure.restrict K := by
  have hKm := hK.isClosed.measurableSet
  let μ := (volume : Measure ℂ).restrict Floer.openDisc
  have hp (z : ℂ) (hz : z ∈ K) : 0 < (S.density z).toReal := by
    obtain ⟨_, hd, ht, _⟩ := hS.2.2.2.2.2 z (hKd hz)
    exact ENNReal.toReal_pos hd.ne' ht.ne
  obtain ⟨a, ha, hlow⟩ := exists_positive_compact_lower hK
    (hS.2.2.2.1.continuousOn.mono hKd) hp
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  refine ⟨c, ENNReal.inv_ne_top.2 ha', ?_⟩
  change μ.restrict K ≤ c • _
  have hm : S.measure = μ.withDensity S.density :=
    restrict_withDensity isOpen_ball.measurableSet _
  rw [hm, restrict_withDensity hKm, ← withDensity_smul _ hS.2.2.2.2.1]
  conv_lhs => rw [← withDensity_one (μ := μ.restrict K)]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hKm] with z hz
  have hd : ENNReal.ofReal a ≤ S.density z := (ENNReal.ofReal_le_ofReal (hlow z hz)).trans
    ENNReal.ofReal_toReal_le
  change 1 ≤ c * S.density z
  calc
    1 = c * ENNReal.ofReal a := (ENNReal.inv_mul_cancel ha' ENNReal.ofReal_ne_top).symm
    _ ≤ c * S.density z := mul_le_mul_right hd c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_apply_sourceFrame_le (S : SobolevData) (z : ℂ) (A : ℂ →L[ℝ] V)
    (v : ℝ × ℝ) : ‖A (S.sourceFrame z v)‖ ≤
      2 * ‖v‖ * ‖(A (S.first z), A (S.second z))‖ := by
  rw [SobolevData.sourceFrame_apply, map_add, map_smul, map_smul]
  calc
    _ ≤ ‖v.1‖ * ‖A (S.first z)‖ + ‖v.2‖ * ‖A (S.second z)‖ := by
      simpa only [norm_smul] using norm_add_le (v.1 • A (S.first z)) (v.2 • A (S.second z))
    _ ≤ ‖v‖ * ‖(A (S.first z), A (S.second z))‖ +
        ‖v‖ * ‖(A (S.first z), A (S.second z))‖ := by
      gcongr
      · exact norm_fst_le v
      · exact norm_fst_le (A (S.first z), A (S.second z))
      · exact norm_snd_le v
      · exact norm_snd_le (A (S.first z), A (S.second z))
    _ = _ := by ring

theorem exists_polygonCompact_pointwiseJetComparison (hS : S.Valid d)
    (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℂ → V) ⦃z⦄, z ∈ K → z ∈ Floer.openDisc →
      ‖ξ z‖ ≤ C * ‖weightedJet S d ξ z‖ ∧
      ‖fderiv ℝ ξ z‖ ≤ C * ‖weightedJet S d ξ z‖ := by
  obtain ⟨A, hA, hnorm⟩ := Floer.V4.exists_norm_bounds_of_compact_injective_family hK
    S.sourceFrame ((S.contDiffOn_sourceFrame hS).continuousOn.mono hKd)
    (fun z hz ↦ (hS.2.2.2.2.2 z (hKd hz)).2.2.2.1)
  obtain ⟨a, ha, hlow⟩ := exists_positive_compact_lower hK
    (hS.2.2.1.continuousOn.mono hKd) (fun z hz ↦ (hS.2.2.2.2.2 z (hKd hz)).1)
  let C := max 1 (2 * A) / a
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans (le_max_left _ _)) ha.le
  refine ⟨C, hC, fun ξ z hz hzo ↦ ?_⟩
  let L := fderiv ℝ ξ z
  let Z := (ξ z, L (S.first z), L (S.second z))
  have hSpos := (hS.2.2.2.2.2 z (hKd hz)).1
  have hj : ‖weightedJet S d ξ z‖ = S.weight z * ‖Z‖ := by
    have hn : d.surface ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hzo) (DiscBoundaryExpansion.openDisc_subset_surface d)
    rw [weightedJet, fderivWithin_of_mem_nhds hn, norm_smul, Real.norm_eq_abs, abs_of_pos hSpos]
  have hrec : ‖Z‖ ≤ (1 / a) * ‖weightedJet S d ξ z‖ := by
    rw [hj, ← mul_assoc]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ha, one_mul]
    exact hlow z hz
  have hTwo : 2 * A ≤ max 1 (2 * A) := le_max_right _ _
  have hZ : (1 / a) ≤ C := div_le_div_of_nonneg_right (le_max_left _ _) ha.le
  refine ⟨(norm_fst_le Z).trans (hrec.trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))), ?_⟩
  have hLf : ‖L‖ ≤ (2 * A) * ‖Z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let q := (S.sourceFrame z).inverse v
    have hq : S.sourceFrame z q = v := (S.sourceFrame_isInvertible hS (hKd hz)).self_apply_inverse _
    have hn := (hnorm z hz q).2
    rw [hq] at hn
    calc
      ‖L v‖ = ‖L (S.sourceFrame z q)‖ := by rw [hq]
      _ ≤ 2 * ‖q‖ * ‖Z.2‖ := norm_apply_sourceFrame_le S z L q
      _ ≤ 2 * (A * ‖v‖) * ‖Z‖ := by gcongr; exact norm_snd_le Z
      _ = (2 * A * ‖Z‖) * ‖v‖ := by ring
  exact hLf.trans (calc
    (2 * A) * ‖Z‖ ≤ max 1 (2 * A) * ‖Z‖ := mul_le_mul_of_nonneg_right hTwo (norm_nonneg _)
    _ ≤ max 1 (2 * A) * ((1 / a) * ‖weightedJet S d ξ z‖) :=
      mul_le_mul_of_nonneg_left hrec (zero_le_one.trans (le_max_left _ _))
    _ = C * ‖weightedJet S d ξ z‖ := by dsimp [C]; ring)

end JainFirst.NativeInterface
