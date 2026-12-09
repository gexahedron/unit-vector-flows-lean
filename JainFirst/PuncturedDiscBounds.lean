module

public import JainFirst.DiscCornerPower
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact

/-! Uniform positive bounds after removable finite singularities on a compact domain. -/

public noncomputable section

open Complex Filter Function Metric Set Topology

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι]

/-- A positive continuous function on a compact domain with finitely many deleted
points is bounded above and below if it has a positive continuous local extension
at each deleted point. -/
theorem exists_reciprocal_bounds_of_finite_near {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (a : ι → X) {f : X → ℝ}
    (hf : ContinuousOn f (K \ range a)) (hf₀ : ∀ z ∈ K \ range a, 0 < f z)
    (hNear : ∀ i, ∃ g : X → ℝ, ContinuousAt g (a i) ∧ 0 < g (a i) ∧
      f =ᶠ[𝓝[K \ range a] (a i)] g) :
    ∃ C > (0 : ℝ), ∀ z ∈ K \ range a, C⁻¹ ≤ f z ∧ f z ≤ C := by
  classical
  choose g hg hg₀ hgEq using hNear
  let L (i : ι) : ℝ := g i (a i) / 2
  let U (i : ι) : ℝ := g i (a i) + 1
  have hLocal (i : ι) :
      ∃ r > (0 : ℝ), ∀ z ∈ ball (a i) r ∩ (K \ range a), L i ≤ f z ∧ f z ≤ U i := by
    have hIoo : Ioo (L i) (U i) ∈ 𝓝 (g i (a i)) :=
      Ioo_mem_nhds (half_lt_self (hg₀ i)) (lt_add_of_pos_right _ one_pos)
    have he := ((hg i).continuousWithinAt (s := K \ range a)).tendsto.eventually hIoo
    have h := (hgEq i).and he
    have h' : {z | L i ≤ f z ∧ f z ≤ U i} ∈ 𝓝[K \ range a] (a i) :=
      h.mono fun z hz ↦ hz.1.symm ▸ ⟨hz.2.1.le, hz.2.2.le⟩
    exact Metric.mem_nhdsWithin_iff.mp h'
  choose r hr hBall using hLocal
  let S := K \ ⋃ i, ball (a i) (r i)
  have hS : IsCompact S := hK.diff (isOpen_iUnion fun _ ↦ isOpen_ball)
  have hSub : S ⊆ K \ range a := by
    rintro z ⟨hzK, hzU⟩
    refine ⟨hzK, ?_⟩
    rintro ⟨i, rfl⟩
    exact hzU (mem_iUnion.mpr ⟨i, mem_ball_self (hr i)⟩)
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn (hf.mono hSub)).bddAbove
  have hInv : ContinuousOn (fun z ↦ (f z)⁻¹) S :=
    (hf.mono hSub).inv₀ (fun z hz ↦ (hf₀ z (hSub hz)).ne')
  obtain ⟨M', hM'⟩ := (hS.image_of_continuousOn hInv).bddAbove
  let c (i : ι) := max 0 (max (U i) (L i)⁻¹)
  let C : ℝ := max 1 (max M M') + ∑ i, c i
  have hc (i : ι) : 0 ≤ c i := le_max_left _ _
  have hC₀ : 0 < C :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hc i)))
  have hC₁ (i : ι) : c i ≤ C := by
    exact (Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _)))
  have hC₂ : max M M' ≤ C :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hc i))
  refine ⟨C, hC₀, fun z hz ↦ ?_⟩
  have hz₀ := hf₀ z hz
  by_cases h : z ∈ ⋃ i, ball (a i) (r i)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hF := hBall i z ⟨hi, hz⟩
    have hL : 0 < L i := half_pos (hg₀ i)
    have hl : (f z)⁻¹ ≤ (L i)⁻¹ := (inv_le_inv₀ hz₀ hL).2 hF.1
    have hInvC : (f z)⁻¹ ≤ C := hl.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hC₁ i)))
    refine ⟨(inv_le_comm₀ hC₀ hz₀).2 hInvC, ?_⟩
    exact hF.2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hC₁ i)))
  · have hzS : z ∈ S := ⟨hz.1, h⟩
    have hInvC : (f z)⁻¹ ≤ C := (hM' ⟨z, hzS, rfl⟩).trans ((le_max_right _ _).trans hC₂)
    exact ⟨(inv_le_comm₀ hC₀ hz₀).2 hInvC,
      (hM ⟨z, hzS, rfl⟩).trans ((le_max_left _ _).trans hC₂)⟩

variable [Nonempty ι]

/-- Euclidean distance to the closest mark, with an explicit minimum over the finite indexing. -/
def markedDiscDistance (a : ι → Circle) (z : ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖z - (a i : ℂ)‖

theorem continuous_markedDiscDistance (a : ι → Circle) : Continuous (markedDiscDistance a) := by
  exact Continuous.finset_inf'_apply _ (fun _ _ ↦ (continuous_id.sub continuous_const).norm)

theorem markedDiscDistance_pos (a : ι → Circle) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    0 < markedDiscDistance a z := by
  rw [markedDiscDistance, Finset.lt_inf'_iff]
  exact fun i _ ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))

theorem markedDiscDistance_le (a : ι → Circle) (z : ℂ) (i : ι) :
    markedDiscDistance a z ≤ ‖z - (a i : ℂ)‖ :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_eq_markedDiscDistance (a : ι → Circle) (z : ℂ) :
    ∃ i, markedDiscDistance a z = ‖z - (a i : ℂ)‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun i ↦ ‖z - (a i : ℂ)‖)
  exact ⟨i, hi⟩

/-- Near a specified distinct mark, the closest-mark norm is its actual radial norm. -/
theorem markedDiscDistance_eventually_eq (a : ι → Circle) (ha : Injective a) (i : ι) :
    markedDiscDistance a =ᶠ[𝓝 (a i : ℂ)] fun z ↦ ‖z - (a i : ℂ)‖ := by
  have hc (j : ι) : Continuous fun z : ℂ ↦ ‖z - (a j : ℂ)‖ :=
    (continuous_id.sub continuous_const).norm
  have he (j : ι) : ∀ᶠ z in 𝓝 (a i : ℂ), ‖z - (a i : ℂ)‖ ≤ ‖z - (a j : ℂ)‖ := by
    by_cases h : j = i
    · subst j
      exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    · have hj : ((a i : Circle) : ℂ) ≠ (a j : ℂ) :=
        fun hj ↦ h (ha (Subtype.ext hj)).symm
      exact ((hc i).continuousAt.eventually_lt (hc j).continuousAt (by
        rw [sub_self, norm_zero]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hj))).mono (fun _ hz ↦ hz.le)
  filter_upwards [Filter.eventually_all.mpr he] with z hz
  exact le_antisymm (markedDiscDistance_le a z i) (Finset.le_inf' _ _ fun j _ ↦ hz j)

/-- The singular reciprocal is bounded by the finite sum of the radial reciprocals
that occur in the Hardy estimates. -/
theorem inv_markedDiscDistance_le_sum (a : ι → Circle) (z : ℂ) :
    (markedDiscDistance a z)⁻¹ ≤ ∑ i, ‖z - (a i : ℂ)‖⁻¹ := by
  classical
  obtain ⟨i, hi⟩ := exists_eq_markedDiscDistance a z
  rw [hi]
  exact Finset.single_le_sum (f := fun j ↦ ‖z - (a j : ℂ)‖⁻¹)
    (fun j _ ↦ inv_nonneg.mpr (norm_nonneg (z - (a j : ℂ)))) (Finset.mem_univ i)

end JainFirst.CornerCap
