module

public import JainFirst.Unconditional.MovingEndInverse.Recorded
public import JainFirst.Unconditional.FixedContinuationChain.Caps

/-! Energy and index bounds for the index-zero homotopy space. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

open JainFirst.Unconditional.FixedContinuationChain

theorem zero_limit_energy {X V : Type} [AddCommGroup V] {N : ℕ}
    (A : V →ₗ[ℤ] ℝ) (cap : X → V)
    {o i : X} {a b : Fin (N+1) → X}
    (ho : a 0 = o) (hi : b (Fin.last N) = i) (hm : ∀ t : Fin N, b t.castSucc = a t.succ)
    (F : ℕ → V) (G : Fin (N+1) → V) (k : Fin (N+1) → ℤ)
    (e f : ℕ → ℝ) (w g : Fin (N+1) → ℝ)
    (h : Tendsto (fun m ↦ e m - f m) atTop (𝓝 (∑ j, (w j - g j))))
    (hu : ∀ m, f m = A (F m) + A (cap i) - A (cap o))
    (hv : ∀ t, g t = A (G t) + A (cap (b t)) - A (cap (a t)))
    (hd : ∀ m, A (F m - ∑ t, G t) = Real.pi * ((0 - ∑ t, k t : ℤ) : ℝ)) :
    Tendsto e atTop (𝓝 ((∑ t, w t) + Real.pi * ((0 - ∑ t, k t : ℤ) : ℝ))) := by
  let d := Real.pi * ((0 - ∑ t, k t : ℤ) : ℝ)
  rw [Finset.sum_sub_distrib] at h
  have ht := h.add_const ((∑ i, g i) + d)
  rw [← add_assoc,sub_add_cancel] at ht
  apply ht.congr'
  filter_upwards with m
  have he : f m - ∑ j, g j = d := by
    rw [hu]
    simp_rw [hv]
    have hc := matched_cap_difference (fun x ↦ A (cap x)) (A (F m)) (fun t ↦ A (G t)) ho hi hm
    rw [hc,← map_sum,← map_sub]
    exact hd m
  rw [← he]
  abel

variable {N : ℕ}

theorem zero_index_budget {i o : C(ChordInterval,M)}
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)
    (σ : ℕ → ℕ) (a : Fin (N+1) → ℕ → ℝ)
    (hd : ∀ j k, j < k → Tendsto (fun n ↦ a k n - a j n) atTop atTop)
    (X : Fin (N+1) → Layer form) (hv : ∀ j, Observed u σ (a j) (X j))
    (k : Fin (N+1) → ℤ)
    (he : Tendsto (fun n ↦ (u (σ n)).energy) atTop
      (𝓝 ((∑ j, (X j).strip.energy) + Real.pi * ((0 - ∑ j, k j : ℤ) : ℝ)))) :
    ∑ j, k j ≤ 0 := by
  have h := observed_energy_le u σ a hd X hv he
  by_contra! h'
  have hn : ((0 - ∑ j, k j : ℤ) : ℝ) < 0 := by
    exact_mod_cast sub_neg.mpr h'
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg Real.pi_pos hn)).not_ge h

theorem zero_total_of_bound (k : Fin (N+1) → ℤ) (j : Fin (N+1))
    (hj : -1 ≤ k j) (hk : ∀ i, i ≠ j → 0 ≤ k i) (hs : ∑ i, k i ≤ 0)
    (he : Even (0 - ∑ i, k i)) : ∑ i, k i = 0 := by
  classical
  have hn := Finset.sum_nonneg (s := Finset.univ.erase j) (f := k)
    (fun i hi ↦ hk i (Finset.mem_erase.mp hi).1)
  have hc := Finset.sum_erase_add _ k (Finset.mem_univ j)
  obtain ⟨z,hz⟩ := he
  omega

theorem zero_levels (k : Fin (N+1) → ℤ) (hk : ∀ i, 0 ≤ k i) (hs : ∑ i, k i ≤ 0) :
    ∀ i, k i = 0 := by
  intro i
  exact le_antisymm ((Finset.single_le_sum (f := k) (fun j _ ↦ hk j)
    (Finset.mem_univ i)).trans hs) (hk i)

/-- The only possible negative term is at the parameterized level. -/
theorem one_break_or_none (k : Fin (N+1) → ℤ) (j : Fin (N+1))
    (hj : -1 ≤ k j) (hk : ∀ i, i ≠ j → 0 ≤ k i) (hs : ∑ i, k i = 0) :
    (∀ i, k i = 0) ∨ (k j = -1 ∧ ∃ i, i ≠ j ∧ k i = 1 ∧
      ∀ a, a ≠ j → a ≠ i → k a = 0) := by
  classical
  by_cases hn : 0 ≤ k j
  · exact .inl (zero_levels k (fun i ↦ by
      by_cases h : i = j
      · exact h.symm ▸ hn
      · exact hk i h) hs.le)
  have hj' : k j = -1 := by omega
  have hu : ∑ i ∈ Finset.univ.erase j, k i = 1 := by
    have hc := Finset.sum_erase_add _ k (Finset.mem_univ j)
    omega
  have hnot : ¬ ∀ i ∈ Finset.univ.erase j, k i = 0 := by
    intro h
    exact one_ne_zero (hu.symm.trans (Finset.sum_eq_zero h))
  simp only [not_forall] at hnot
  obtain ⟨i,hi,hi'⟩ := hnot
  have hnon : ∀ a ∈ Finset.univ.erase j, 0 ≤ k a := fun a ha ↦ hk a (Finset.mem_erase.mp ha).1
  have hp := Finset.single_le_sum hnon hi
  have := hnon i hi
  refine .inr ⟨hj',i,(Finset.mem_erase.mp hi).1,by omega,?_⟩
  intro a hja hia
  have hmem : a ∈ (Finset.univ.erase j).erase i :=
    Finset.mem_erase.mpr ⟨hia,Finset.mem_erase.mpr ⟨hja,Finset.mem_univ a⟩⟩
  have hx := Finset.single_le_sum (f := k)
    (fun b hb ↦ hnon b (Finset.mem_erase.mp hb).2) hmem
  have hc := Finset.sum_erase_add _ k hi
  have hl := hk a hja
  omega

end JainFirst.Unconditional.MovingEndInverse
