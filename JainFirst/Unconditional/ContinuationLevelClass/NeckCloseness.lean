module

public import JainFirst.Unconditional.ContinuationChordMatching.Generic

/-!
# Quantitative complementary-neck closeness on the original clock

The fixed selected centre family was already matched by full chord paths.
The actual source slices on every complementary neck, including both
noncompact tails, stay uniformly close to that *same* full chord. This
uses the original vanishing-window reading and not a replacement chord
or an equality of only the two ends of a chord.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped BigOperators Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {X : Type*} [PseudoMetricSpace X] {N : ℕ}

/-- Every fixed sufficiently large common cut has uniformly small error on
all complementary necks of the original selected sequence. The allowable
radius depends on the desired error, not on the sequence index. The
interior neck is tied to the actual right end of its preceding level. -/
theorem eventual_neck_closeness_of_signed_chord_readings
    (p : ℕ → ℝ → X) (hp : ∀ n, Continuous (p n))
    (c : Fin (N + 1) → ℕ → ℝ) (k : Fin (N + 1)) (hk : ∀ n, c k n = 0)
    (hmono : ∀ n, Monotone (fun i ↦ c i n))
    (hdiv : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (F : Bool → Set X) (hsep : ∀ b, ∃ ρ > 0, ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → ρ ≤ dist x y)
    (hneck : ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → (∀ i, R ≤ |s - c i n|) → ∃ x ∈ F b, dist (p n s) x < ε)
    (lev : Fin (N + 1) → ℝ → X) (r : Fin (N + 1) → X)
    (hr : ∀ i, r i ∈ F (decide (k ≤ i)))
    (htop : ∀ i, Tendsto (lev i) atTop (𝓝 (r i)))
    (hconv : ∀ i, ∃ R : ℝ, ∀ s ≥ R,
      Tendsto (fun n ↦ p n (c i n + s)) atTop (𝓝 (lev i s)))
    {out inp : X} (hout : out ∈ F false) (hinp : inp ∈ F true)
    (hpout : ∀ n, Tendsto (p n) atBot (𝓝 out)) (hpinp : ∀ n, Tendsto (p n) atTop (𝓝 inp))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      (∀ j : Fin N, c j.castSucc n + R ≤ c j.succ n - R) ∧
      (∀ s ≤ c 0 n - R, dist (p n s) out < θ) ∧
      (∀ s ≥ c (Fin.last N) n + R, dist (p n s) inp < θ) ∧
      (∀ (j : Fin N) s, s ∈ Icc (c j.castSucc n + R) (c j.succ n - R) →
        dist (p n s) (r j.castSucc) < θ) := by
  obtain ⟨ρf, hρf, hsepf⟩ := hsep false
  obtain ⟨ρt, hρt, hsept⟩ := hsep true
  let ε : ℝ := min θ (min (ρf / 2) (ρt / 2))
  have hε : 0 < ε := lt_min hθ (lt_min (half_pos hρf) (half_pos hρt))
  have hεθ : ε ≤ θ := min_le_left _ _
  have hsep2 (b : Bool) : ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → 2 * ε ≤ dist x y := by
    intro x hx y hy hxy
    cases b with
    | false =>
      have hδ : ε ≤ ρf / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hδ, hsepf x hx y hy hxy]
    | true =>
      have hδ : ε ≤ ρt / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hδ, hsept x hx y hy hxy]
  obtain ⟨Rf, hRf⟩ := hneck false ε hε
  obtain ⟨Rt, hRt⟩ := hneck true ε hε
  choose Rl hRl using hconv
  let Rc : ℝ := ∑ i, |Rl i|
  have hRc (i : Fin (N + 1)) : Rl i ≤ Rc :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |Rl j|)
      (fun j _ ↦ abs_nonneg (Rl j)) (Finset.mem_univ i))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦
    (Metric.tendsto_nhds.1 (htop i)) (ε / 2) (half_pos hε))
  let R₀ := max 1 (max (max Rf Rt) (max Rc s₁))
  have h₁ : (1 : ℝ) ≤ R₀ := le_max_left _ _
  have hRf₀ : Rf ≤ R₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRt₀ : Rt ≤ R₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRc₀ : Rc ≤ R₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs₁₀ : s₁ ≤ R₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R₀, zero_lt_one.trans_le h₁, ?_⟩
  intro R hR
  have hRpos : (0 : ℝ) < R := zero_lt_one.trans_le (h₁.trans hR)
  have hstarts : ∀ᶠ n in atTop, ∀ i, dist (p n (c i n + R)) (r i) < ε := by
    refine (eventually_all.2 fun i ↦ ?_)
    have h₀ := (Metric.tendsto_nhds.1 (hRl i R ((hRc i).trans (hRc₀.trans hR)))) _ (half_pos hε)
    filter_upwards [h₀] with n hn
    have h := dist_triangle (p n (c i n + R)) (lev i R) (r i)
    linarith only [h, hn, hs₁ R (hs₁₀.trans hR) i]
  have hgaps : ∀ᶠ n in atTop, ∀ j : Fin N, c j.castSucc n + R ≤ c j.succ n - R := by
    refine eventually_all.2 fun j ↦ ?_
    filter_upwards [(hdiv j.castSucc j.succ Fin.castSucc_lt_succ).eventually
      (eventually_ge_atTop (2 * R))] with n hn
    linarith only [hn]
  filter_upwards [hstarts, hgaps, hRf, hRt] with n hStart hGap hNf hNt
  have hneg_near (s : ℝ) (hs : s ≤ c 0 n - R) : ∃ x ∈ F false, dist (p n s) x < ε := by
    have hzero : c 0 n ≤ c k n := hmono n (Fin.zero_le k)
    rw [hk n] at hzero
    refine hNf s (by exact (show s < 0 by
      linarith only [hs, hzero, hRpos])) fun i ↦ ?_
    have hci := hmono n (Fin.zero_le i)
    exact (show Rf ≤ -(s - c i n) by linarith only [hRf₀.trans hR, hs, hci]).trans (neg_le_abs _)
  have hpos_near (s : ℝ) (hs : c (Fin.last N) n + R ≤ s) :
      ∃ x ∈ F true, dist (p n s) x < ε := by
    have hzero : c k n ≤ c (Fin.last N) n := hmono n (Fin.le_last k)
    rw [hk n] at hzero
    refine hNt s (by exact (show 0 < s by
      linarith only [hs, hzero, hRpos])) fun i ↦ ?_
    have hci := hmono n (Fin.le_last i)
    exact (show Rt ≤ s - c i n by linarith only [hRt₀.trans hR, hs, hci]).trans (le_abs_self _)
  refine ⟨hGap, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, hxs⟩ := hneg_near s hs
    obtain ⟨a, ha, haq⟩ := ((eventually_le_atBot s).and
      ((Metric.tendsto_nhds.1 (hpout n)) ε hε)).exists
    have he := eq_of_continuous_path_near (hp n) ha (hsep2 false)
      (fun t ht ↦ hneg_near t (ht.2.trans hs)) hout hx haq hxs
    rw [← he] at hxs
    exact hxs.trans_le hεθ
  · intro s hs
    obtain ⟨x, hx, hxs⟩ := hpos_near s hs
    obtain ⟨b, hb, hbq⟩ := ((eventually_ge_atTop s).and
      ((Metric.tendsto_nhds.1 (hpinp n)) ε hε)).exists
    have he := eq_of_continuous_path_near (hp n) hb (hsep2 true)
      (fun t ht ↦ hpos_near t (hs.trans ht.1)) hx hinp hxs hbq
    rw [he] at hxs
    exact hxs.trans_le hεθ
  · intro j s hs
    have hfar (t : ℝ) (ht : t ∈ Icc (c j.castSucc n + R) (c j.succ n - R))
        (A : ℝ) (hA : A ≤ R) (i : Fin (N + 1)) : A ≤ |t - c i n| := by
      by_cases hij : i ≤ j.castSucc
      · have hc := hmono n hij
        exact (show A ≤ t - c i n by linarith only [hc, hA, ht.1]).trans (le_abs_self _)
      · have hj : j.succ ≤ i := by
          rw [not_le, Fin.lt_def] at hij
          rw [Fin.le_iff_val_le_val]
          simp only [Fin.val_succ, Fin.val_castSucc] at hij ⊢
          omega
        have hc := hmono n hj
        exact (show A ≤ -(t - c i n) by linarith only [hc, hA, ht.2]).trans (neg_le_abs _)
    have hconnected (b : Bool) (hrb : r j.castSucc ∈ F b)
        (H : ∀ t ∈ Icc (c j.castSucc n + R) (c j.succ n - R),
          ∃ x ∈ F b, dist (p n t) x < ε) : dist (p n s) (r j.castSucc) < θ := by
      obtain ⟨x, hx, hsx⟩ := H s hs
      have he := eq_of_continuous_path_near (hp n) hs.1 (hsep2 b)
        (fun t ht ↦ H t ⟨ht.1, ht.2.trans hs.2⟩) hrb hx (hStart j.castSucc) hsx
      rw [← he] at hsx
      exact hsx.trans_le hεθ
    by_cases hki : k ≤ j.castSucc
    · apply hconnected true (by simpa only [decide_eq_true hki] using hr j.castSucc)
      intro t ht
      have hc : c k n ≤ c j.castSucc n := hmono n hki
      rw [hk n] at hc
      have hp : 0 < t := by linarith only [hc, hRpos, ht.1]
      exact hNt t (by exact hp) (hfar t ht Rt (hRt₀.trans hR))
    · apply hconnected false (by simpa only [decide_eq_false hki] using hr j.castSucc)
      have hik : j.succ ≤ k := by
        rw [not_le, Fin.lt_def] at hki
        rw [Fin.le_iff_val_le_val]
        simp only [Fin.val_succ, Fin.val_castSucc] at hki ⊢
        omega
      intro t ht
      have hc : c j.succ n ≤ c k n := hmono n hik
      rw [hk n] at hc
      have hp : t < 0 := by linarith only [hc, hRpos, ht.2]
      exact hNf t (by exact hp)
        (hfar t ht Rf (hRf₀.trans hR))

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.eventual_neck_closeness_of_signed_chord_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.eventual_neck_closeness_of_signed_chord_readings
