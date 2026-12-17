module

public import JainFirst.Unconditional.MovingEndInverse.Recorded
public import JainFirst.Unconditional.FixedContinuationChain.Caps

/-! Compare the corrected energy with the observed energy on either compact neck. -/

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


theorem matched_energy {X V ι : Type} [AddCommGroup V] [Fintype ι] {n : ℕ}
    (e : Fin (n+1) ≃ ι) (A : V →ₗ[ℤ] ℝ) (cap : X → ℝ)
    {o i : X} {a b : ι → X}
    (ho : a (e 0) = o) (hi : b (e (Fin.last n)) = i)
    (hm : ∀ j : Fin n, b (e j.castSucc) = a (e j.succ))
    (F : ℕ → V) (G : ι → V) (q : ℤ) (k : ι → ℤ)
    (E f : ℕ → ℝ) (w g : ι → ℝ)
    (h : Tendsto f atTop (𝓝 (∑ j, g j)))
    (hu : ∀ m, E m - f m = A (F m) + cap i - cap o)
    (hv : ∀ j, w j - g j = A (G j) + cap (b j) - cap (a j))
    (hd : ∀ m, A (F m - ∑ j, G (e j)) = Real.pi * ((q - ∑ j, k (e j) : ℤ) : ℝ))
    (hp : Even (q - ∑ j, k (e j)))
    (hq : q ≤ 0) (hk : -1 ≤ ∑ j, k j)
    (hl : ∀ r, Tendsto E atTop (𝓝 r) → ∑ j, w j ≤ r) :
    ∑ j, k j = q ∧ Tendsto E atTop (𝓝 (∑ j, w j)) := by
  simp only [e.sum_comp] at hd hp
  let d := Real.pi * ((q - ∑ j, k j : ℤ) : ℝ)
  have he (m : ℕ) : E m - f m - ∑ j, (w j - g j) = d := by
    rw [hu]
    simp_rw [hv]
    have hc := FixedContinuationChain.matched_cap_difference cap
      (a := fun j ↦ a (e j)) (b := fun j ↦ b (e j))
      (A (F m)) (fun j ↦ A (G (e j))) ho hi hm
    rw [← e.sum_comp (fun j ↦ A (G j) + cap (b j) - cap (a j)),hc,
      e.sum_comp (fun j ↦ A (G j)),← map_sum,← map_sub]
    exact hd m
  have ht : Tendsto E atTop (𝓝 ((∑ j, w j) + d)) := by
    have hh := (h.sub_const (∑ j, g j)).add_const ((∑ j, w j) + d)
    rw [sub_self,zero_add] at hh
    apply hh.congr'
    filter_upwards with m
    rw [← he m,Finset.sum_sub_distrib]
    abel
  have hs : ∑ j, k j ≤ q := by
    by_contra! h'
    have hneg : ((q - ∑ j, k j : ℤ) : ℝ) < 0 := by exact_mod_cast sub_neg.mpr h'
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg Real.pi_pos hneg)).not_ge (hl _ ht)
  obtain ⟨z,hz⟩ := hp
  have hsum : ∑ j, k j = q := by omega
  exact ⟨hsum,by simpa only [d,hsum,sub_self,Int.cast_zero,mul_zero,add_zero] using ht⟩

end JainFirst.Unconditional.MovingEndInverse
