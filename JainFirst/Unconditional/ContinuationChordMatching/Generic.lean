module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary lemmas for matching the chords of continuation levels

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

* `tendsto_zero_of_escaping_subsequence`: the vanishing of the window mass of the ordered-levels extraction
  is stated for full sequences of shifts escaping every selected centre. The same vanishing holds along any
  strictly increasing reindexing: the shifts are completed to a full escaping sequence. No subsequence, shift
  or centre is chosen; the statement is pure bookkeeping on the published clause.
* `eq_of_continuous_path_near`: a continuous path which stays within `ε` of a `2ε`-separated set and starts
  within `ε` of `x` and ends within `ε` of `y` (both in the set) has `x = y`. This is the "the chord cannot
  change along the neck" step.
* `exists_pos_separation_of_finite`: a finite set of a metric space is uniformly separated.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false

/-- **The residual clause along a reindexing.** If `m n (a n) → 0` for every full sequence of shifts `a`
escaping every centre `c i`, then also `m (φ k) (a k) → 0` for every strictly increasing `φ` and shifts
`a k` escaping every `c i (φ k)`. -/
theorem tendsto_zero_of_escaping_subsequence {ι : Type*} [Fintype ι] (c : ι → ℕ → ℝ)
    (m : ℕ → ℝ → ℝ)
    (hres : ∀ a : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |a n - c i n|) atTop atTop) →
      Tendsto (fun n ↦ m n (a n)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun k ↦ |a k - c i (φ k)|) atTop atTop) :
    Tendsto (fun k ↦ m (φ k) (a k)) atTop (𝓝 0) := by
  classical
  let far : ℕ → ℝ := fun n ↦ (∑ j, |c j n|) + n
  let s : ℕ → ℝ := fun n ↦ if h : ∃ k, φ k = n then a h.choose else far n
  have hs (k : ℕ) : s (φ k) = a k := by
    have h : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    simp only [s, dite_eq_left h]
    exact congrArg a (hφ.injective h.choose_spec)
  have hfar (i : ι) (n : ℕ) : (n : ℝ) ≤ |far n - c i n| := by
    have h1 : |c i n| ≤ ∑ j, |c j n| :=
      Finset.single_le_sum (f := fun j ↦ |c j n|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : c i n ≤ |c i n| := le_abs_self _
    have h3 : far n - c i n ≤ |far n - c i n| := le_abs_self _
    simp only [far] at h3 ⊢
    linarith
  have hesc (i : ι) : Tendsto (fun n ↦ |s n - c i n|) atTop atTop := by
    refine tendsto_atTop.2 fun A ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 (ha i) A)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge A
    filter_upwards [eventually_ge_atTop (max (φ K) n₀)] with n hn
    by_cases h : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := h
      rw [hs k]
      exact hK k (hφ.le_iff_le.1 ((le_max_left _ _).trans hn))
    · simp only [s, dite_eq_right h]
      have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
      exact hn₀.trans (hn'.trans (hfar i n))
  have h := (hres s hesc).comp hφ.tendsto_atTop
  refine h.congr fun k ↦ ?_
  simp only [comp_apply, hs k]

/-- **The chord cannot change along a neck.** A continuous path that stays within `ε` of a set `F` whose
distinct points are at distance at least `2ε`, starting within `ε` of `x ∈ F` and ending within `ε` of
`y ∈ F`, forces `x = y`. -/
theorem eq_of_continuous_path_near {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) {F : Set X} {ε : ℝ}
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ε ≤ dist x y)
    (hnear : ∀ s ∈ Icc a b, ∃ x ∈ F, dist (f s) x < ε)
    {x y : X} (hx : x ∈ F) (hy : y ∈ F) (ha : dist (f a) x < ε) (hb : dist (f b) y < ε) :
    x = y := by
  let U : Set ℝ := f ⁻¹' ball x ε
  let V : Set ℝ := f ⁻¹' ⋃ z ∈ F \ {x}, ball z ε
  have hU : IsOpen U := isOpen_ball.preimage hf
  have hV : IsOpen V := (isOpen_biUnion fun _ _ ↦ isOpen_ball).preimage hf
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro s hsU hsV
    simp only [V, mem_preimage, mem_iUnion, mem_ball, exists_prop] at hsV
    obtain ⟨z, ⟨hzF, hzx⟩, hz⟩ := hsV
    have hzx' : x ≠ z := fun h ↦ hzx (h ▸ rfl)
    have h1 : dist x z ≤ dist x (f s) + dist (f s) z := dist_triangle _ _ _
    have h2 : dist x (f s) < ε := by rw [dist_comm]; exact hsU
    have := hsep x hx z hzF hzx'
    linarith
  have hcover : Icc a b ⊆ U ∪ V := by
    intro s hs
    obtain ⟨z, hzF, hz⟩ := hnear s hs
    by_cases hzx : z = x
    · left
      subst hzx
      exact hz
    · right
      simp only [V, mem_preimage, mem_iUnion, mem_ball, exists_prop]
      exact ⟨z, ⟨hzF, hzx⟩, hz⟩
  have haU : a ∈ U := ha
  have hIcc : Icc a b ⊆ U := by
    rcases isPreconnected_Icc.subset_or_subset hU hV hUV hcover with h | h
    · exact h
    · exact (Set.disjoint_left.1 hUV haU (h (left_mem_Icc.2 hab))).elim
  have hbU : dist (f b) x < ε := hIcc (right_mem_Icc.2 hab)
  by_contra hxy
  have h1 : dist x y ≤ dist x (f b) + dist (f b) y := dist_triangle _ _ _
  have h2 : dist x (f b) < ε := by rw [dist_comm]; exact hbU
  have := hsep x hx y hy hxy
  linarith

/-- **A finite set is uniformly separated.** -/
theorem exists_pos_separation_of_finite {X : Type*} [MetricSpace X] {F : Set X} (hF : F.Finite) :
    ∃ ρ > 0, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ρ ≤ dist x y := by
  let P : Set (X × X) := {p | p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2}
  have hP : P.Finite := (hF.prod hF).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  rcases P.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun x hx y hy hxy ↦ ?_⟩
    have : (x, y) ∈ P := ⟨hx, hy, hxy⟩
    rw [hE] at this
    exact this.elim
  · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image P (fun p ↦ dist p.1 p.2) hP hne
    exact ⟨dist p.1 p.2, dist_pos.2 hp.2.2, fun x hx y hy hxy ↦ hmin (x, y) ⟨hx, hy, hxy⟩⟩

end JainFirst.Unconditional.ContinuationChordMatching
