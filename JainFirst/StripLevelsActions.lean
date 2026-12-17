module

public import JainFirst.StripLevelsNeck
import all JainFirst.StripEndEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Cancellation of the two slice actions at a matching chord

The common chord may be nonconstant. Uniform convergence of the two endpoint jets
to the same value and speed gives the same limiting slice action at both cuts.
Finite-neck Stokes then proves vanishing area without requiring the chord itself
to have zero action or the maps themselves to converge to the chart centre.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1

/-- The radial action of actual smooth slices is continuous under uniform convergence
of their values and within derivatives. The limiting speed is displayed explicitly. -/
theorem tendsto_sliceAction_of_uniform_jets {σ : SymplecticForm V}
    {v : ℕ → ℝ → V} {x y : ℝ → V}
    (hv : ∀ n, ContDiffOn ℝ 1 (v n) T)
    (hx : ContinuousOn x T) (hy : ContinuousOn y T)
    (hval : TendstoUniformlyOn v x atTop T)
    (hder : TendstoUniformlyOn (fun n ↦ derivWithin (v n) T) y atTop T) :
    Tendsto (fun n ↦ stripSliceAction σ (v n)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ t in T, σ (x t) (y t))) := by
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hB (v w : V) : B v w = σ v w := by simp [B]
  have hc (n : ℕ) : ContinuousOn (fun t ↦ B (v n t) (derivWithin (v n) T t)) T :=
    (continuousOn_const.clm_apply (hv n).continuousOn).clm_apply
      ((hv n).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  obtain ⟨Cx, hxB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨Cy, hyB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hCx : 0 ≤ Cx := (norm_nonneg _).trans (hxB 0 (by simp))
  have hCy : 0 ≤ Cy := (norm_nonneg _).trans (hyB 0 (by simp))
  have hbound : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict T,
      ‖B (v n t) (derivWithin (v n) T t)‖ ≤ ‖B‖ * (1 + Cx) * (1 + Cy) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hval 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.1 hder 1 zero_lt_one] with n hn hd
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    have hvB : ‖v n t‖ ≤ 1 + Cx := by
      have h := norm_le_norm_sub_add (v n t) (x t)
      have he := hn t ht
      rw [dist_eq_norm, norm_sub_rev] at he
      linarith [hxB t ht]
    have hdB : ‖derivWithin (v n) T t‖ ≤ 1 + Cy := by
      have h := norm_le_norm_sub_add (derivWithin (v n) T t) (y t)
      have he := hd t ht
      rw [dist_eq_norm, norm_sub_rev] at he
      linarith [hyB t ht]
    exact (B.le_opNorm₂ _ _).trans (by gcongr)
  have hlim : ∀ᵐ t ∂volume.restrict T,
      Tendsto (fun n ↦ B (v n t) (derivWithin (v n) T t)) atTop (𝓝 (B (x t) (y t))) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      (B.continuous₂.tendsto (x t, y t)).comp
        ((hval.tendsto_at ht).prodMk_nhds (hder.tendsto_at ht))
  have hInt := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ ‖B‖ * (1 + Cx) * (1 + Cy))
    (Eventually.of_forall fun n ↦ (hc n).aestronglyMeasurable measurableSet_Icc)
    hbound (integrableOn_const (by simp)) hlim
  have heq (n : ℕ) : stripSliceAction σ (v n) =
      (1 / 2 : ℝ) * ∫ t in T, B (v n t) (derivWithin (v n) T t) := by
    rw [stripSliceAction, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change σ (v n t) (deriv (v n) t) = B (v n t) (derivWithin (v n) T t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (hB _ _).symm
  simpa only [heq, hB] using hInt.const_mul (1 / 2 : ℝ)

/-- Matching `C¹` cut slices give zero limiting area on a whole neck in a common
symplectic chart. A nonconstant common chord is allowed. -/
theorem tendsto_neck_area_zero_of_matching_C1_slices
    {σ : SymplecticForm V} {u : ℕ → ℝ × ℝ → V} {a b : ℕ → ℝ}
    {L₀ L₁ : Submodule ℝ V} {x y : ℝ → V}
    (hab : ∀ n, a n < b n)
    (hu : ∀ n, ContDiffOn ℝ 2 (u n) (Icc (a n) (b n) ×ˢ T))
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 0) ∈ L₀)
    (hu₁ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 1) ∈ L₁)
    (hx : ContinuousOn x T) (hy : ContinuousOn y T)
    (hleft : TendstoUniformlyOn (fun n t ↦ u n (a n, t)) x atTop T)
    (hright : TendstoUniformlyOn (fun n t ↦ u n (b n, t)) x atTop T)
    (hleftD : TendstoUniformlyOn (fun n ↦ derivWithin (fun t ↦ u n (a n, t)) T)
      y atTop T)
    (hrightD : TendstoUniformlyOn (fun n ↦ derivWithin (fun t ↦ u n (b n, t)) T)
      y atTop T) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      neckAreaWithin σ (u n) (a n) (b n) z) atTop (𝓝 0) := by
  have hslice (n : ℕ) (s : ℝ) (hs : s ∈ Icc (a n) (b n)) :
      ContDiffOn ℝ 1 (fun t ↦ u n (s, t)) T :=
    ((hu n).of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ ht ↦ ⟨hs, ht⟩)
  have h₀ := tendsto_sliceAction_of_uniform_jets (σ := σ)
    (fun n ↦ hslice n (a n) (left_mem_Icc.mpr (hab n).le)) hx hy hleft hleftD
  have h₁ := tendsto_sliceAction_of_uniform_jets (σ := σ)
    (fun n ↦ hslice n (b n) (right_mem_Icc.mpr (hab n).le)) hx hy hright hrightD
  have h := h₁.sub h₀
  simp only [sub_self] at h
  exact h.congr (fun n ↦ (integral_neckAreaWithin_eq_sliceAction_sub
    (hab n) (hu n) hL₀ hL₁ (hu₀ n) (hu₁ n)).symm)

end JainFirst.StripCompactness
