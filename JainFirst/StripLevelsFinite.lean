module

public import JainFirst.StripLevelsConfinement
public import JainFirst.StripLevelsOrder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite chord separation and geometric small-slice control

A finite injectively labelled chord family has a common separation radius. For
constant chords, compactness of the target and closed boundary conditions turn a
small actual vertical derivative into proximity to the intersection family. These
are the geometric inputs to the whole-neck confinement theorem.
-/

public noncomputable section

open Filter Metric Set
open scoped Topology

namespace JainFirst.StripCompactness

/-- Ordered translations have, on one subsequence, only finite nonnegative relative
offsets or positively diverging offsets. The negative-divergence alternative is
excluded by the order, rather than imposed as an extraction hypothesis. -/
theorem exists_subseq_ordered_translation_differences {N : ℕ}
    (shift : ℕ → Fin N → ℝ) (hshift : ∀ n, Monotone (shift n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i j, i ≤ j →
      (∃ d ≥ 0, Tendsto (fun n ↦ shift (σ n) j - shift (σ n) i) atTop (𝓝 d)) ∨
      Tendsto (fun n ↦ shift (σ n) j - shift (σ n) i) atTop atTop := by
  obtain ⟨σ, hσ, hdiff⟩ := exists_subseq_translation_differences shift
  refine ⟨σ, hσ, fun i j hij ↦ ?_⟩
  have hnonneg (n : ℕ) : 0 ≤ shift (σ n) j - shift (σ n) i :=
    sub_nonneg.mpr (hshift _ hij)
  rcases hdiff i j with ⟨d, hd⟩ | htop | hbot
  · exact Or.inl ⟨d, isClosed_Ici.mem_of_tendsto hd (Eventually.of_forall hnonneg), hd⟩
  · exact Or.inr htop
  · obtain ⟨n, hn⟩ := (hbot.eventually (eventually_lt_atBot (0 : ℝ))).exists
    exact (not_lt_of_ge (hnonneg n) hn).elim

/-- A finite injectively labelled family in a metric space has one positive
separation radius for all distinct members. This also applies to entire chord maps
with their uniform metric. -/
theorem exists_positive_chord_separation {M C : Type*} [MetricSpace M] [Finite C]
    (x : C → M) (hx : Function.Injective x) :
    ∃ ε > 0, ∀ i j, i ≠ j → 3 * ε ≤ dist (x i) (x j) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have h (s : Finset (C × C)) :
      ∃ ε > 0, ∀ p ∈ s, p.1 ≠ p.2 → 3 * ε ≤ dist (x p.1) (x p.2) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p s hp ih =>
      obtain ⟨ε, hε, hs⟩ := ih
      by_cases hne : p.1 = p.2
      · refine ⟨ε, hε, fun q hq hneq ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact (hneq hne).elim
        · exact hs q hq hneq
      · have hdist : 0 < dist (x p.1) (x p.2) := dist_pos.mpr (hx.ne hne)
        refine ⟨min ε (dist (x p.1) (x p.2) / 3),
          lt_min hε (by positivity), fun q hq hneq ↦ ?_⟩
        rcases Finset.mem_insert.1 hq with hqp | hq
        · subst q
          linarith [min_le_right ε (dist (x p.1) (x p.2) / 3)]
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
            (hs q hq hneq)
  obtain ⟨ε, hε, hsep⟩ := h Finset.univ
  exact ⟨ε, hε, fun i j hij ↦ hsep (i, j) (Finset.mem_univ _) hij⟩

/-- A sufficiently small within-time derivative puts every slice near a constant
chord, uniformly over all paths in the compact target. The endpoint conditions and
intersection coverage are the exact geometric assumptions. -/
theorem exists_small_derivative_near_constant_chord
    {V C : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K L₀ L₁ : Set V} {x : C → V}
    (hK : IsCompact K) (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    (hcover : K ∩ L₀ ∩ L₁ ⊆ range x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc (0 : ℝ) 1) →
      v 0 ∈ K ∩ L₀ → v 1 ∈ K ∩ L₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin v (Icc (0 : ℝ) 1) t‖ ≤ δ) →
      ∃ c, ∀ t ∈ Icc (0 : ℝ) 1, dist (v t) (x c) < ε := by
  obtain ⟨d, hd, hsmall⟩ := exists_small_slice_near_constant_chord hK hL₀ hL₁ hcover hε
  refine ⟨d / 2, half_pos hd, fun v hv hv₀ hv₁ hder ↦ ?_⟩
  apply hsmall v hv₀ hv₁
  intro t ht
  have hm := Convex.norm_image_sub_le_of_norm_derivWithin_le
    (x := (0 : ℝ)) (y := t)
    (hv.differentiableOn one_ne_zero)
    hder (convex_Icc (0 : ℝ) 1) (by simp) ht
  have htB : ‖t - 0‖ ≤ 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  rw [dist_eq_norm]
  exact hm.trans_lt ((mul_le_mul_of_nonneg_left htB (half_pos hd).le).trans_lt
    (by simpa using half_lt_self hd))

end JainFirst.StripCompactness
