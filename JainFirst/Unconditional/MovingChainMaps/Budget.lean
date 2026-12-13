module
public import JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation

public import JainFirst.Unconditional.FixedContinuationFiniteness.Transition
public import JainFirst.Unconditional.FixedContinuationChain.Caps

/-! The signed cap terms cancel and parity excludes the apparent loss of one unit of index. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Unconditional.FixedContinuationChain

theorem one_limit_by_cancellation {X V : Type} [AddCommGroup V] {N : ℕ}
    (j : Fin (N+1)) (A : V →ₗ[ℤ] ℝ) (cost : X → ℝ)
    {o i : X} {a b : Fin (N+1) → X}
    (ho : a 0 = o) (hi : b (Fin.last N) = i) (hm : ∀ t : Fin N, b t.castSucc = a t.succ)
    (F : ℕ → V) (G : Fin (N+1) → V) (k : Fin (N+1) → ℤ)
    (e : ℕ → ℝ) (w : Fin (N+1) → ℝ) {f : ℕ → ℝ} {g : ℝ}
    (h : Tendsto f atTop (𝓝 g))
    (hu : ∀ m, e m = A (F m) + cost i - cost o + f m)
    (hv : ∀ t, w t = A (G t) + cost (b t) - cost (a t) + (if t = j then g else 0))
    (hd : ∀ m, A (F m - ∑ t, G t) = Real.pi * ((1 - ∑ t, k t : ℤ) : ℝ)) :
    Tendsto e atTop (𝓝 ((∑ t, w t) + Real.pi * ((1 - ∑ t, k t : ℤ) : ℝ))) := by
  let c := ∑ t, w t
  have hw : c = (∑ t, (A (G t) + cost (b t) - cost (a t))) + g := by
    unfold c
    simp_rw [hv]
    rw [Finset.sum_add_distrib]
    simp
  have ht := (h.sub_const g).const_add (c + Real.pi * ((1 - ∑ t, k t : ℤ) : ℝ))
  rw [sub_self,add_zero] at ht
  apply ht.congr'
  filter_upwards with m
  have ha := hd m
  rw [map_sub,map_sum] at ha
  have hb := matched_cap_difference cost (A (F m)) (fun t ↦ A (G t)) ho hi hm
  rw [hu m,hw]
  linarith

theorem one_index_exhausted {N : ℕ} (k : Fin (N+1) → ℤ)
    (hn : ∀ i, 0 ≤ k i) (hp : Even (1 - ∑ i, k i))
    {m : ℝ} (h : m ≤ m + Real.pi * ((1 - ∑ i, k i : ℤ) : ℝ)) :
    ∑ i, k i = 1 := by
  have hl := Finset.sum_nonneg (s := Finset.univ) (f := k) (fun i _ ↦ hn i)
  have hu : ∑ i, k i ≤ 1 := by
    by_contra! h'
    have hneg : ((1 - ∑ i, k i : ℤ) : ℝ) < 0 := by
      exact_mod_cast sub_neg.mpr h'
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg Real.pi_pos hneg)).not_ge h
  obtain ⟨t,ht⟩ := hp
  omega

theorem single_level {N : ℕ} (k : Fin (N+1) → ℤ)
    (hn : ∀ i, 0 ≤ k i) (hs : ∑ i, k i = 1) :
    ∃ j, k j = 1 ∧ ∀ i, i ≠ j → k i = 0 := by
  classical
  have h : ¬ ∀ i, k i = 0 := fun h ↦ one_ne_zero (hs.symm.trans (Finset.sum_eq_zero fun i _ ↦ h i))
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hc := Finset.sum_erase_add _ k (Finset.mem_univ j)
  have hl := Finset.sum_nonneg (s := Finset.univ.erase j) (f := k) (fun i _ ↦ hn i)
  have hp := hn j
  refine ⟨j,by omega,?_⟩
  intro i hi
  have hu := Finset.single_le_sum (f := k) (fun i _ ↦ hn i)
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
  have := hn i
  omega

end JainFirst.Unconditional.FixedContinuationFiniteness
