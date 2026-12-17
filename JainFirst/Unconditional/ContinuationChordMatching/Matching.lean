module

public import JainFirst.Unconditional.ContinuationChordMatching.Generic

/-!
# The matching argument along the necks of an ordered chain of levels

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

`matched_of_readings` is the metric skeleton of the manuscript argument, stated for an arbitrary family of
continuous paths `p n : ℝ → X` (in the application: the slices `s ↦ u_{σ n}(s, ·)` of the selected
continuation strips, `X = C(ChordInterval, M)`), ordered centres `c i n` with a zero centre `k`, and for
every level `i` a path `lev i` (the slices of the completed level) whose ends are `ℓ i` (at `-∞`) and
`r i` (at `+∞`). The hypotheses are:

* `hneck`: on each side `b` of the zero centre, every point at distance at least `R` from all centres has
  its slice within `ε` of the set `F b` (eventually in `n`) — the vanishing neck energy read through the
  small-energy closeness to chords;
* `hsep`: each `F b` is uniformly separated — the discreteness of chords;
* `hconv`: at every fixed offset `s` beyond a radius, the slices at `c i n + s` converge to `lev i s` — the
  local convergence of the selected level;
* `hbot`, `htop`: the level converges at its two ends to `ℓ i`, `r i`, which lie in the chord set of the
  datum on that side;
* `hpout`, `hpinp`: every path converges at its two ends to the fixed outer chords `out`, `inp`.

The conclusion is the matched chain: `ℓ 0 = out`, `r (Fin.last N) = inp` and `r i = ℓ (i + 1)`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false

section Matching

variable {X : Type*} [PseudoMetricSpace X] {N : ℕ}

private theorem centre_mono {c : Fin (N + 1) → ℕ → ℝ} (hinc : ∀ n i j, i < j → c i n < c j n)
    (n : ℕ) {i j : Fin (N + 1)} (hij : i ≤ j) : c i n ≤ c j n := by
  rcases hij.lt_or_eq with h | rfl
  · exact (hinc n i j h).le
  · exact le_rfl

private theorem side_true {s : ℝ} (h : 0 < s) : (if true then 0 < s else s < 0) := by simpa using h

private theorem side_false {s : ℝ} (h : s < 0) : (if false then 0 < s else s < 0) := by simpa using h

/-- **The matched chain from the neck readings.** See the module docstring. -/
theorem matched_of_readings (p : ℕ → ℝ → X) (hp : ∀ n, Continuous (p n))
    (c : Fin (N + 1) → ℕ → ℝ) (k : Fin (N + 1)) (hk : ∀ n, c k n = 0)
    (hinc : ∀ n i j, i < j → c i n < c j n)
    (hdiv : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (F : Bool → Set X) (hsep : ∀ b, ∃ ρ > 0, ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → ρ ≤ dist x y)
    (hneck : ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → (∀ i, R ≤ |s - c i n|) → ∃ x ∈ F b, dist (p n s) x < ε)
    (lev : Fin (N + 1) → ℝ → X) (ℓ r : Fin (N + 1) → X)
    (hℓ : ∀ i, ℓ i ∈ F (decide (k < i))) (hr : ∀ i, r i ∈ F (decide (k ≤ i)))
    (hbot : ∀ i, Tendsto (lev i) atBot (𝓝 (ℓ i))) (htop : ∀ i, Tendsto (lev i) atTop (𝓝 (r i)))
    (hconv : ∀ i, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      Tendsto (fun n ↦ p n (c i n + s)) atTop (𝓝 (lev i s)))
    {out inp : X} (hout : out ∈ F false) (hinp : inp ∈ F true)
    (hpout : ∀ n, Tendsto (p n) atBot (𝓝 out)) (hpinp : ∀ n, Tendsto (p n) atTop (𝓝 inp)) :
    ℓ 0 = out ∧ r (Fin.last N) = inp ∧ ∀ j : Fin N, r j.castSucc = ℓ j.succ := by
  -- the separation and the tolerance
  obtain ⟨ρf, hρf, hsepf⟩ := hsep false
  obtain ⟨ρt, hρt, hsept⟩ := hsep true
  set ε : ℝ := min (ρf / 2) (ρt / 2) with hεdef
  have hε : 0 < ε := lt_min (half_pos hρf) (half_pos hρt)
  have hsep2 (b : Bool) : ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → 2 * ε ≤ dist x y := by
    intro x hx y hy hxy
    cases b with
    | false =>
      have h1 := hsepf x hx y hy hxy
      have h2 : ε ≤ ρf / 2 := min_le_left _ _
      linarith
    | true =>
      have h1 := hsept x hx y hy hxy
      have h2 : ε ≤ ρt / 2 := min_le_right _ _
      linarith
  -- the neck radius
  obtain ⟨Rf, hRf⟩ := hneck false ε hε
  obtain ⟨Rt, hRt⟩ := hneck true ε hε
  choose Rl hRl using hconv
  set Rc : ℝ := ∑ i, |Rl i| with hRcdef
  have hRc (i : Fin (N + 1)) : Rl i ≤ Rc :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |Rl j|)
      (fun j _ ↦ abs_nonneg (Rl j)) (Finset.mem_univ i))
  -- the offset
  have hε2 : 0 < ε / 2 := half_pos hε
  have hoff : ∀ᶠ s in atTop, max (max Rf Rt) (max Rc 1) ≤ s ∧
      (∀ i, dist (lev i s) (r i) < ε / 2) ∧ ∀ i, dist (lev i (-s)) (ℓ i) < ε / 2 := by
    refine (eventually_ge_atTop _).and ((eventually_all.2 fun i ↦ ?_).and
      (eventually_all.2 fun i ↦ ?_))
    · exact (Metric.tendsto_nhds.1 (htop i)) _ hε2
    · exact tendsto_neg_atTop_atBot.eventually ((Metric.tendsto_nhds.1 (hbot i)) _ hε2)
  obtain ⟨s₁, hs₁R, hs₁r, hs₁ℓ⟩ := hoff.exists
  have hs₁f : Rf ≤ s₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hs₁R)
  have hs₁t : Rt ≤ s₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hs₁R)
  have hs₁c : Rc ≤ s₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hs₁R)
  have hs₁1 : 1 ≤ s₁ := (le_max_right _ _).trans ((le_max_right _ _).trans hs₁R)
  have hs₁0 : 0 < s₁ := by linarith
  -- one good index `n`
  have hgood : ∀ᶠ n in atTop,
      (∀ i, dist (p n (c i n + s₁)) (lev i s₁) < ε / 2) ∧
      (∀ i, dist (p n (c i n + -s₁)) (lev i (-s₁)) < ε / 2) ∧
      (∀ i j, i < j → 2 * s₁ ≤ c j n - c i n) ∧
      (∀ s : ℝ, (if false then 0 < s else s < 0) → (∀ i, Rf ≤ |s - c i n|) →
        ∃ x ∈ F false, dist (p n s) x < ε) ∧
      (∀ s : ℝ, (if true then 0 < s else s < 0) → (∀ i, Rt ≤ |s - c i n|) →
        ∃ x ∈ F true, dist (p n s) x < ε) := by
    refine (eventually_all.2 fun i ↦ ?_).and ((eventually_all.2 fun i ↦ ?_).and
      ((eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_).and (hRf.and hRt)))
    · have h := hRl i s₁ (by rw [abs_of_pos hs₁0]; exact (hRc i).trans hs₁c)
      exact (Metric.tendsto_nhds.1 h) _ hε2
    · have h := hRl i (-s₁) (by rw [abs_neg, abs_of_pos hs₁0]; exact (hRc i).trans hs₁c)
      exact (Metric.tendsto_nhds.1 h) _ hε2
    · by_cases hij : i < j
      · filter_upwards [(hdiv i j hij).eventually (eventually_ge_atTop (2 * s₁))] with n hn _
        exact hn
      · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  obtain ⟨n, hA, hB, hC, hNf, hNt⟩ := hgood.exists
  have hmono : ∀ {i j : Fin (N + 1)}, i ≤ j → c i n ≤ c j n := fun h ↦ centre_mono hinc n h
  have hck : c k n = 0 := hk n
  -- distance from every centre for points of a neck
  have hfar_between {i i' : Fin (N + 1)} (hii' : i.val + 1 = i'.val) {s : ℝ}
      (hs : s ∈ Icc (c i n + s₁) (c i' n + -s₁)) (R : ℝ) (hR : R ≤ s₁) :
      ∀ j, R ≤ |s - c j n| := by
    intro j
    by_cases hj : j ≤ i
    · have h := hmono hj
      have : R ≤ s - c j n := by linarith [hs.1]
      exact this.trans (le_abs_self _)
    · have hj' : i' ≤ j := by
        rw [Fin.le_iff_val_le_val]
        have : i.val < j.val := by
          rw [not_le, Fin.lt_def] at hj
          exact hj
        omega
      have h := hmono hj'
      have : R ≤ -(s - c j n) := by linarith [hs.2]
      exact this.trans (neg_le_abs _)
  refine ⟨?_, ?_, ?_⟩
  · -- the outer chord at `-∞`
    have hlow : ∀ᶠ a in atBot, a ≤ c 0 n + -s₁ ∧ dist (p n a) out < ε :=
      (eventually_le_atBot _).and ((Metric.tendsto_nhds.1 (hpout n)) _ hε)
    obtain ⟨a₁, ha₁, ha₁d⟩ := hlow.exists
    have hℓ0 : ℓ 0 ∈ F false := by
      have h := hℓ 0
      rwa [show decide (k < 0) = false from decide_eq_false (Fin.not_lt_zero k)] at h
    have hend : dist (p n (c 0 n + -s₁)) (ℓ 0) < ε := by
      have := hB 0
      have h2 := hs₁ℓ 0
      calc _ ≤ dist (p n (c 0 n + -s₁)) (lev 0 (-s₁)) + dist (lev 0 (-s₁)) (ℓ 0) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add this h2
        _ = ε := add_halves ε
    refine (eq_of_continuous_path_near (hp n) ha₁ (hsep2 false) ?_ hout hℓ0 ha₁d hend).symm
    intro s hs
    have hneg : s < 0 := by
      have h0k := hmono (Fin.zero_le k)
      linarith [hs.2]
    refine hNf s (side_false hneg) fun j ↦ ?_
    have h := hmono (Fin.zero_le j)
    have : Rf ≤ -(s - c j n) := by linarith [hs.2]
    exact this.trans (neg_le_abs _)
  · -- the outer chord at `+∞`
    have hhigh : ∀ᶠ b₁ in atTop, c (Fin.last N) n + s₁ ≤ b₁ ∧ dist (p n b₁) inp < ε :=
      (eventually_ge_atTop _).and ((Metric.tendsto_nhds.1 (hpinp n)) _ hε)
    obtain ⟨b₁, hb₁, hb₁d⟩ := hhigh.exists
    have hrl : r (Fin.last N) ∈ F true := by
      have h := hr (Fin.last N)
      rwa [show decide (k ≤ Fin.last N) = true from decide_eq_true (Fin.le_last k)] at h
    have hstart : dist (p n (c (Fin.last N) n + s₁)) (r (Fin.last N)) < ε := by
      have := hA (Fin.last N)
      have h2 := hs₁r (Fin.last N)
      calc _ ≤ dist (p n (c (Fin.last N) n + s₁)) (lev (Fin.last N) s₁) +
            dist (lev (Fin.last N) s₁) (r (Fin.last N)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add this h2
        _ = ε := add_halves ε
    refine eq_of_continuous_path_near (hp n) hb₁ (hsep2 true) ?_ hrl hinp hstart hb₁d
    intro s hs
    have hpos : 0 < s := by
      have hkl := hmono (Fin.le_last k)
      linarith [hs.1]
    refine hNt s (side_true hpos) fun j ↦ ?_
    have h := hmono (Fin.le_last j)
    have : Rt ≤ s - c j n := by linarith [hs.1]
    exact this.trans (le_abs_self _)
  · -- consecutive levels
    intro j
    have hlt : j.castSucc < j.succ := Fin.castSucc_lt_succ
    have hval : j.castSucc.val + 1 = j.succ.val := by simp
    have hgap := hC j.castSucc j.succ hlt
    have hab : c j.castSucc n + s₁ ≤ c j.succ n + -s₁ := by linarith
    have hstart : dist (p n (c j.castSucc n + s₁)) (r j.castSucc) < ε := by
      have := hA j.castSucc
      have h2 := hs₁r j.castSucc
      calc _ ≤ dist (p n (c j.castSucc n + s₁)) (lev j.castSucc s₁) +
            dist (lev j.castSucc s₁) (r j.castSucc) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add this h2
        _ = ε := add_halves ε
    have hend : dist (p n (c j.succ n + -s₁)) (ℓ j.succ) < ε := by
      have := hB j.succ
      have h2 := hs₁ℓ j.succ
      calc _ ≤ dist (p n (c j.succ n + -s₁)) (lev j.succ (-s₁)) +
            dist (lev j.succ (-s₁)) (ℓ j.succ) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add this h2
        _ = ε := add_halves ε
    by_cases hki : k ≤ j.castSucc
    · -- both chords on the positive side
      have hr' : r j.castSucc ∈ F true := by
        have h := hr j.castSucc
        rwa [show decide (k ≤ j.castSucc) = true from decide_eq_true hki] at h
      have hℓ' : ℓ j.succ ∈ F true := by
        have h := hℓ j.succ
        rwa [show decide (k < j.succ) = true from decide_eq_true (lt_of_le_of_lt hki hlt)] at h
      refine eq_of_continuous_path_near (hp n) hab (hsep2 true) ?_ hr' hℓ' hstart hend
      intro s hs
      have hpos : 0 < s := by
        have h := hmono hki
        linarith [hs.1]
      exact hNt s (side_true hpos) (hfar_between hval hs Rt hs₁t)
    · -- both chords on the negative side
      have hik : j.succ ≤ k := by
        rw [not_le, Fin.lt_def] at hki
        rw [Fin.le_iff_val_le_val]
        simp only [Fin.val_succ, Fin.val_castSucc] at hki ⊢
        omega
      have hr' : r j.castSucc ∈ F false := by
        have h := hr j.castSucc
        rwa [show decide (k ≤ j.castSucc) = false from decide_eq_false hki] at h
      have hℓ' : ℓ j.succ ∈ F false := by
        have h := hℓ j.succ
        rwa [show decide (k < j.succ) = false from decide_eq_false (not_lt.2 hik)] at h
      refine eq_of_continuous_path_near (hp n) hab (hsep2 false) ?_ hr' hℓ' hstart hend
      intro s hs
      have hneg : s < 0 := by
        have h := hmono hik
        linarith [hs.2]
      exact hNf s (side_false hneg) (hfar_between hval hs Rf hs₁f)

end Matching

end JainFirst.Unconditional.ContinuationChordMatching
