module

public import JainFirst.StripLevelsOrder
import Mathlib.Data.Fin.Tuple.Sort

/-! # A fixed order of finitely many separated longitudinal profiles -/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

/-- Absolute separation of finitely many centers gives one fixed permutation
and one strict subsequence with all signed consecutive differences growing.
The order is eventually the same on the whole finite list. -/
theorem exists_ordered_separated_longitudinal_centers {N : ℕ}
    (c : Fin N → ℕ → ℝ)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) :
    ∃ (ρ : ℕ → ℕ) (π : Equiv.Perm (Fin N)), StrictMono ρ ∧
      (∀ i j, i < j → Tendsto (fun n ↦ c (π j) (ρ n) - c (π i) (ρ n)) atTop atTop) ∧
      ∀ᶠ n in atTop, StrictMono (fun i ↦ c (π i) (ρ n)) := by
  obtain ⟨ρ, hρ, hDiff⟩ := exists_subseq_translation_differences (fun n i ↦ c i n)
  have hSigned (i j : Fin N) (hij : i ≠ j) :
      Tendsto (fun n ↦ c j (ρ n) - c i (ρ n)) atTop atTop ∨
        Tendsto (fun n ↦ c j (ρ n) - c i (ρ n)) atTop atBot := by
    rcases hDiff i j with ⟨d, hd⟩ | h
    · have hAbs : Tendsto (fun n ↦ |c j (ρ n) - c i (ρ n)|) atTop (𝓝 |d|) :=
        continuous_abs.continuousAt.tendsto.comp hd
      have hLarge : ∀ᶠ n in atTop, |d| + 1 < |c j (ρ n) - c i (ρ n)| :=
        ((hSep j i hij.symm).comp hρ.tendsto_atTop).eventually (eventually_gt_atTop _)
      have hSmall := hAbs.eventually (gt_mem_nhds (lt_add_of_pos_right |d| one_pos))
      obtain ⟨n, hl, hs⟩ := (hLarge.and hSmall).exists
      exact (hl.not_gt hs).elim
    exact h
  have hEventually : ∀ᶠ n in atTop, ∀ (i j : Fin N), i ≠ j →
      c i (ρ n) ≠ c j (ρ n) ∧ (c i (ρ n) < c j (ρ n) →
        Tendsto (fun k ↦ c j (ρ k) - c i (ρ k)) atTop atTop) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun n h ↦ (h hij).elim
    rcases hSigned i j hij with ht | hb
    · exact (ht.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hn _ ↦
        ⟨(sub_pos.1 hn).ne, fun _ ↦ ht⟩
    exact (hb.eventually (eventually_lt_atBot (0 : ℝ))).mono fun n hn _ ↦
      ⟨(sub_neg.1 hn).ne.symm, fun hh ↦ ((sub_neg.1 hn).not_gt hh).elim⟩
  obtain ⟨n₀, hn₀⟩ := hEventually.exists
  let f := fun i : Fin N ↦ c i (ρ n₀)
  let π := Tuple.sort f
  have hsorted := Tuple.monotone_sort f
  have hOrder (i j : Fin N) (hij : i < j) :
      Tendsto (fun n ↦ c (π j) (ρ n) - c (π i) (ρ n)) atTop atTop := by
    have hp := hn₀ (π i) (π j) (π.injective.ne hij.ne)
    exact hp.2 (lt_of_le_of_ne (hsorted hij.le) hp.1)
  refine ⟨ρ, π, hρ, hOrder, ?_⟩
  change ∀ᶠ n in atTop, ∀ i j : Fin N, i < j → c (π i) (ρ n) < c (π j) (ρ n)
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  by_cases hij : i < j
  · exact ((hOrder i j hij).eventually (eventually_gt_atTop (0 : ℝ))).mono
      fun _ hn _ ↦ sub_pos.1 hn
  exact Eventually.of_forall fun _ h ↦ (hij h).elim

end JainFirst.StripCompactness
