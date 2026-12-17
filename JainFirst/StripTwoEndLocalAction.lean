module

public import JainFirst.StripLevelsActions
import all JainFirst.StripLevelsActions
import all JainFirst.StripLevelsNeck
import all JainFirst.StripEndEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-! Local exactness on a strip with values in one simultaneous Darboux chart. -/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)

/-- In one simultaneous Darboux chart, both sides are isotropic linear
subspaces and the shared limiting chord is the origin. Vanishing of both
first jets at the ends forces the total symplectic area to be zero. -/
theorem integral_stripAreaDensity_eq_zero_of_twoEndJets
    {σ : SymplecticForm V} {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V}
    (hu : ContDiffOn ℝ 2 u S)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s, u (s, 0) ∈ L₀) (hu₁ : ∀ s, u (s, 1) ∈ L₁)
    (harea : IntegrableOn (stripAreaDensity σ u) S₀)
    (hends : ∀ (out : Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
        ‖u (s, t)‖ + ‖fderivWithin ℝ u S (s, t)‖ < ε) :
    (∫ z in S₀, stripAreaDensity σ u z) = 0 := by
  let b (n : ℕ) : ℝ := (n : ℝ) + 1
  let a (n : ℕ) : ℝ := -b n
  let K (n : ℕ) := Ioo (a n) (b n) ×ˢ Ioo (0 : ℝ) 1
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [b]; linarith) tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atBot := tendsto_neg_atTop_atBot.comp hb
  have hab (n : ℕ) : a n < b n := by
    dsimp [a, b]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub (n : ℕ) : Icc (a n) (b n) ×ˢ T ⊆ S := prod_mono (subset_univ _) subset_rfl
  have hslice (s : ℝ) (t : ℝ) (ht : t ∈ T) :
      derivWithin (fun r ↦ u (s, r)) T t = fderivWithin ℝ u S (s, t) (0, 1) := by
    have hd := (hu.differentiableOn (by norm_num) (s, t)
      ⟨mem_univ s, ht⟩).hasFDerivWithinAt
    have hi : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    exact (hd.comp_hasDerivWithinAt t hi.hasDerivWithinAt
      (fun _ hr ↦ ⟨mem_univ _, hr⟩)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hjet (out : Bool) (cut : ℕ → ℝ)
      (hcut : Tendsto cut atTop (if out then atBot else atTop)) :
      TendstoUniformlyOn (fun n t ↦ u (cut n, t)) (fun _ ↦ 0) atTop T ∧
      TendstoUniformlyOn (fun n ↦ derivWithin (fun t ↦ u (cut n, t)) T)
        (fun _ ↦ 0) atTop T := by
    constructor
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
      filter_upwards [hcut.eventually (hends out ε hε)] with n hn t ht
      rw [dist_comm, dist_zero_right]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hn t ht)
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
      filter_upwards [hcut.eventually (hends out ε hε)] with n hn t ht
      rw [dist_comm, dist_zero_right, hslice (cut n) t ht]
      exact (((fderivWithin ℝ u S (cut n, t)).le_opNorm (0, 1)).trans (by
        simp [Prod.norm_def])).trans_lt
          ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt (hn t ht))
  obtain ⟨haval, hader⟩ := hjet true a ha
  obtain ⟨hbval, hbder⟩ := hjet false b hb
  have hzero := tendsto_neck_area_zero_of_matching_C1_slices
    (σ := σ) (u := fun _ ↦ u) hab (fun n ↦ hu.mono (hsub n)) hL₀ hL₁
    (fun _ s _ ↦ hu₀ s) (fun _ s _ ↦ hu₁ s) continuousOn_const continuousOn_const
    haval hbval hader hbder
  have hKopen (n : ℕ) : IsOpen (K n) := isOpen_Ioo.prod isOpen_Ioo
  have hKsub (n : ℕ) : K n ⊆ Icc (a n) (b n) ×ˢ T :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have heq (n : ℕ) :
      (∫ z in K n, stripAreaDensity σ u z) =
        ∫ z in Icc (a n) (b n) ×ˢ T, neckAreaWithin σ u (a n) (b n) z := by
    calc
      _ = ∫ z in K n, neckAreaWithin σ u (a n) (b n) z := by
        apply setIntegral_congr_fun (hKopen n).measurableSet
        intro z hz
        have hN := mem_of_superset ((hKopen n).mem_nhds hz) (hKsub n)
        rw [neckAreaWithin, stripAreaDensity, fderivWithin_of_mem_nhds hN]
      _ = _ := by
        rw [Measure.volume_eq_prod]
        exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
  have hmono : Monotone K := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact prod_mono (Ioo_subset_Ioo (by dsimp [a, b]; linarith)
      (by dsimp [b]; linarith)) subset_rfl
  have hUnion : ⋃ n, K n = S₀ := by
    ext z
    constructor
    · rintro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ⟨mem_univ _, hn.2⟩
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
      refine mem_iUnion.2 ⟨n, ⟨?_, hz.2⟩⟩
      exact ⟨by dsimp [a, b]; linarith [neg_le_abs z.1],
        by dsimp [b]; linarith [le_abs_self z.1]⟩
  have hlim := tendsto_setIntegral_of_monotone (fun n ↦ (hKopen n).measurableSet) hmono
    (by rwa [hUnion] : IntegrableOn (stripAreaDensity σ u) (⋃ n, K n))
  rw [hUnion] at hlim
  exact tendsto_nhds_unique hlim (hzero.congr fun n ↦ (heq n).symm)

end JainFirst.StripCompactness
