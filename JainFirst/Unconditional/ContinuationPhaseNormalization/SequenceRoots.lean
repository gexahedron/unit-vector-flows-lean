module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Small roots of the same phase along the original sequence

Only the derivative at the limiting map is used.  A positive derivative gives
opposite signs at arbitrarily small fixed radii, and continuity preserves those
signs for nearby maps.  The intermediate value theorem supplies zeros.
Choosing a zero of least absolute value on one fixed compact interval makes
the chosen roots tend to zero without extracting a subsequence or requiring
derivatives at the nearby continuous maps.
-/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPhaseNormalization

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A derivative equal to one gives strict opposite signs at arbitrarily
small symmetric radii. -/
theorem exists_small_signed_radius (f : ℝ → ℝ)
    (hzero : f 0 = 0) (hderiv : HasDerivAt f 1 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ f (-d) < 0 ∧ 0 < f d := by
  have hs : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → 0 < f t / t := by
    have h := hderiv.tendsto_slope.eventually (lt_mem_nhds zero_lt_one)
    have h' := eventually_nhdsWithin_iff.1 h
    filter_upwards [h'] with t ht hne
    have ht' := ht (by simpa only [mem_compl_iff, mem_singleton_iff] using hne)
    simpa only [slope_def_field, hzero, sub_zero] using ht'
  obtain ⟨δ, hδ, hBound⟩ := Metric.eventually_nhds_iff.1 hs
  let d := min δ ε / 2
  have hd : 0 < d := half_pos (lt_min hδ hε)
  have hdδ : d < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hdε : d < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  have hP : 0 < f d / d :=
    hBound (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using hdδ) (ne_of_gt hd)
  have hN : 0 < f (-d) / (-d) :=
    hBound (by simpa only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd] using hdδ)
      (neg_ne_zero.mpr (ne_of_gt hd))
  refine ⟨d, hd, hdε, ?_, (div_pos_iff_of_pos_right hd).1 hP⟩
  rcases div_pos_iff.1 hN with h | h
  · linarith [h.2]
  · exact h.1

/-- Local continuity of the same scalar phase and its normalized derivative
at the original centre give vanishing roots on the entire supplied sequence.
There is no change of sequence, phase or limiting centre. -/
theorem exists_roots_tendsto_zero_of_local_continuity
    {Y : Type} [TopologicalSpace Y] (F : ℝ → Y → ℝ)
    {U : Set (ℝ × Y)} (hU : IsOpen U) {y₀ : Y} (hCentre : (0, y₀) ∈ U)
    (hF : ContinuousOn (uncurry F) U)
    (hzero : F 0 y₀ = 0) (hderiv : HasDerivAt (fun r ↦ F r y₀) 1 0)
    (m : ℕ → Y) (hm : Tendsto m atTop (𝓝 y₀)) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (q n, m n) ∈ U ∧ F (q n) (m n) = 0 := by
  classical
  obtain ⟨A, hA, V, hV, hRect⟩ := mem_nhds_prod_iff.1 (hU.mem_nhds hCentre)
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨b, hb, hbρ, _, _⟩ :=
    exists_small_signed_radius (fun r ↦ F r y₀) hzero hderiv ρ hρ
  have hInterval {r : ℝ} (hr : r ∈ Icc (-b) b) : r ∈ A := by
    apply hBall
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hr).trans_lt hbρ
  have hDomain {r : ℝ} (hr : r ∈ Icc (-b) b) {y : Y} (hy : y ∈ V) :
      (r, y) ∈ U := hRect ⟨hInterval hr, hy⟩
  have hyV : y₀ ∈ V := mem_of_mem_nhds hV
  have hFibre (y : Y) (hy : y ∈ V) :
      ContinuousOn (fun r ↦ F r y) (Icc (-b) b) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr ↦ hDomain hr hy)
  have hmV : ∀ᶠ n in atTop, m n ∈ V := hm.eventually hV
  have hSmallRoot (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ r ∈ Icc (-b) b, |r| < ε ∧ F r (m n) = 0 := by
    obtain ⟨d, hd, hdSmall, hL, hR⟩ :=
      exists_small_signed_radius (fun r ↦ F r y₀) hzero hderiv (min b ε) (lt_min hb hε)
    have hdb : d < b := hdSmall.trans_le (min_le_left _ _)
    have hdε : d < ε := hdSmall.trans_le (min_le_right _ _)
    have hminus : -d ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    have hplus : d ∈ Icc (-b) b := ⟨by linarith, hdb.le⟩
    have hFL : Tendsto (fun n ↦ F (-d) (m n)) atTop (𝓝 (F (-d) y₀)) :=
      (hF.continuousAt (hU.mem_nhds (hDomain hminus hyV))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hm)
    have hFR : Tendsto (fun n ↦ F d (m n)) atTop (𝓝 (F d y₀)) :=
      (hF.continuousAt (hU.mem_nhds (hDomain hplus hyV))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hm)
    filter_upwards [hmV, hFL.eventually (gt_mem_nhds hL),
      hFR.eventually (lt_mem_nhds hR)] with n hn hLn hRn
    have hsub : Icc (-d) d ⊆ Icc (-b) b := Icc_subset_Icc (neg_le_neg hdb.le) hdb.le
    obtain ⟨r, hr, hEq⟩ := intermediate_value_Icc (by linarith : -d ≤ d)
      ((hFibre (m n) hn).mono hsub)
      (show (0 : ℝ) ∈ Icc (F (-d) (m n)) (F d (m n)) from ⟨hLn.le, hRn.le⟩)
    exact ⟨r, hsub hr, (abs_le.mpr hr).trans_lt hdε, hEq⟩
  let Good (n : ℕ) : Prop := m n ∈ V ∧ ∃ r ∈ Icc (-b) b, F r (m n) = 0
  have hGood : ∀ᶠ n in atTop, Good n := by
    filter_upwards [hmV, hSmallRoot b hb] with n hn ⟨r, hr, _, hEq⟩
    exact ⟨hn, r, hr, hEq⟩
  have hMinimum (n : ℕ) (hn : Good n) :
      ∃ r ∈ Icc (-b) b, F r (m n) = 0 ∧
        ∀ t ∈ Icc (-b) b, F t (m n) = 0 → |r| ≤ |t| := by
    let J := Icc (-b) b
    let Z : Set J := {r | F r.val (m n) = 0}
    let : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
    have hC : Continuous (fun r : J ↦ F r.val (m n)) := (hFibre (m n) hn.1).domRestrict
    have hZ : IsCompact Z := (isClosed_eq hC continuous_const).isCompact
    obtain ⟨r, hr, hEq⟩ := hn.2
    have hNonempty : Z.Nonempty := ⟨⟨r, hr⟩, hEq⟩
    obtain ⟨q, hq, hMin⟩ := hZ.exists_isMinOn hNonempty continuous_subtype_val.abs.continuousOn
    refine ⟨q.val, q.property, hq, ?_⟩
    intro t ht ht0
    exact hMin (show (⟨t, ht⟩ : J) ∈ Z from ht0)
  let q (n : ℕ) : ℝ := if h : Good n then Classical.choose (hMinimum n h) else 0
  have hSelected (n : ℕ) (hn : Good n) :
      q n ∈ Icc (-b) b ∧ F (q n) (m n) = 0 ∧
        ∀ t ∈ Icc (-b) b, F t (m n) = 0 → |q n| ≤ |t| := by
    dsimp only [q]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (hMinimum n hn)
  refine ⟨q, ?_, ?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hGood, hSmallRoot ε hε] with n hn ⟨r, hr, hrε, hr0⟩
    have hBound := ((hSelected n hn).2.2 r hr hr0).trans_lt hrε
    simpa only [Real.dist_eq, sub_zero] using hBound
  · filter_upwards [hGood] with n hn
    exact ⟨hDomain (hSelected n hn).1 hn.1, (hSelected n hn).2.1⟩

end JainFirst.Unconditional.ContinuationPhaseNormalization
