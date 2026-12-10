module

public import JainFirst.Unconditional.ContinuationLevelClass.NeckCloseness

/-!
# Uniform complementary controls for the same two-level reading

The middle chord is fixed by the supplied component reading.  Connectedness
of each long interval identifies the nearby chord with that exact chord;
the two unbounded intervals retain the original outer chords.  A finite
initial prefix of a centre sequence is clipped only inside this proof to
apply the ordered-centre lemma.  Every conclusion uses the original centre.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {X : Type*} [PseudoMetricSpace X]

/-- A negative escaping component and the unchanged central component
control the whole joining interval and both original infinite tails. -/
theorem negative_complementary_control
    (p : ℕ → ℝ → X) (hp : ∀ n, Continuous (p n))
    (a : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    (F : Bool → Set X)
    (hsep : ∀ b, ∃ ρ > 0, ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → ρ ≤ dist x y)
    (hnear : ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → R ≤ |s| → R ≤ |s - a n| →
      ∃ x ∈ F b, dist (p n s) x < ε)
    (central endpoint : ℝ → X) (out middle inp : X)
    (hout : out ∈ F false) (hmiddle : middle ∈ F false) (hinp : inp ∈ F true)
    (hcentral : ∀ s, Tendsto (fun n ↦ p n s) atTop (𝓝 (central s)))
    (hendpoint : ∀ s, Tendsto (fun n ↦ p n (a n + s)) atTop (𝓝 (endpoint s)))
    (hcentral_in : Tendsto central atTop (𝓝 inp))
    (hendpoint_in : Tendsto endpoint atTop (𝓝 middle))
    (hpout : ∀ n, Tendsto (p n) atBot (𝓝 out))
    (hpinp : ∀ n, Tendsto (p n) atTop (𝓝 inp))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      a n + R ≤ -R ∧
      (∀ s ≤ a n - R, dist (p n s) out < θ) ∧
      (∀ s ≥ R, dist (p n s) inp < θ) ∧
      (∀ s ∈ Icc (a n + R) (-R), dist (p n s) middle < θ) := by
  let a' : ℕ → ℝ := fun n ↦ min (a n) 0
  have heq : a' =ᶠ[atTop] a :=
    (ha.eventually (eventually_le_atBot 0)).mono fun n hn ↦ min_eq_left hn
  have ha' : Tendsto a' atTop atBot := ha.congr' heq.symm
  let c : Fin 2 → ℕ → ℝ := fun i n ↦ if i = 0 then a' n else 0
  let lev : Fin 2 → ℝ → X := fun i ↦ if i = 0 then endpoint else central
  let r : Fin 2 → X := fun i ↦ if i = 0 then middle else inp
  have hk : ∀ n, c (1 : Fin 2) n = 0 := by simp [c]
  have hmono : ∀ n, Monotone (fun i ↦ c i n) := by
    intro n i j hij
    by_cases h : i = j
    · subst j
      exact le_rfl
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    change a' n ≤ 0
    exact min_le_right _ _
  have hdiv : ∀ i j : Fin 2, i < j →
      Tendsto (fun n ↦ c j n - c i n) atTop atTop := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    change Tendsto (fun n ↦ (0 : ℝ) - a' n) atTop atTop
    simpa only [zero_sub, Function.comp_def] using tendsto_neg_atBot_atTop.comp ha'
  have hneck : ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → (∀ i, R ≤ |s - c i n|) →
      ∃ x ∈ F b, dist (p n s) x < ε := by
    intro b ε hε
    obtain ⟨R,hR⟩ := hnear b ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, heq] with n hn he s hs hfar
    exact hn s hs (by simpa [c] using hfar (1 : Fin 2))
      (by simpa [c, he] using hfar (0 : Fin 2))
  have hr : ∀ i : Fin 2, r i ∈ F (decide ((1 : Fin 2) ≤ i)) := by
    intro i
    fin_cases i
    · simpa [r] using hmiddle
    · simpa [r] using hinp
  have htop : ∀ i : Fin 2, Tendsto (lev i) atTop (𝓝 (r i)) := by
    intro i
    fin_cases i
    · simpa [lev, r] using hendpoint_in
    · simpa [lev, r] using hcentral_in
  have hconv : ∀ i : Fin 2, ∃ R : ℝ, ∀ s ≥ R,
      Tendsto (fun n ↦ p n (c i n + s)) atTop (𝓝 (lev i s)) := by
    intro i
    fin_cases i
    · refine ⟨0, fun s _ ↦ ?_⟩
      have h := (hendpoint s).congr' (heq.mono fun n hn ↦
        congrArg (fun t ↦ p n (t + s)) hn.symm)
      simpa [c, lev] using h
    · exact ⟨0, fun s _ ↦ by simpa [c, lev] using hcentral s⟩
  obtain ⟨R₀,hR₀,h⟩ := eventual_neck_closeness_of_signed_chord_readings
    p hp c (1 : Fin 2) hk hmono hdiv F hsep hneck lev r hr htop hconv
    hout hinp hpout hpinp θ hθ
  refine ⟨R₀,hR₀,fun R hR ↦ ?_⟩
  filter_upwards [h R hR, heq] with n hn he
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [c, he] using hn.1 (0 : Fin 1)
  · simpa [c, he] using hn.2.1
  · simpa [c] using hn.2.2.1
  · simpa [c, r, he] using hn.2.2.2 (0 : Fin 1)

/-- The corresponding original-clock control for a positive escaping
component, with the same full middle and outer chords. -/
theorem positive_complementary_control
    (p : ℕ → ℝ → X) (hp : ∀ n, Continuous (p n))
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (F : Bool → Set X)
    (hsep : ∀ b, ∃ ρ > 0, ∀ x ∈ F b, ∀ y ∈ F b, x ≠ y → ρ ≤ dist x y)
    (hnear : ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → R ≤ |s| → R ≤ |s - a n| →
      ∃ x ∈ F b, dist (p n s) x < ε)
    (central endpoint : ℝ → X) (out middle inp : X)
    (hout : out ∈ F false) (hmiddle : middle ∈ F true) (hinp : inp ∈ F true)
    (hcentral : ∀ s, Tendsto (fun n ↦ p n s) atTop (𝓝 (central s)))
    (hendpoint : ∀ s, Tendsto (fun n ↦ p n (a n + s)) atTop (𝓝 (endpoint s)))
    (hcentral_in : Tendsto central atTop (𝓝 middle))
    (hendpoint_in : Tendsto endpoint atTop (𝓝 inp))
    (hpout : ∀ n, Tendsto (p n) atBot (𝓝 out))
    (hpinp : ∀ n, Tendsto (p n) atTop (𝓝 inp))
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
      R ≤ a n - R ∧
      (∀ s ≤ -R, dist (p n s) out < θ) ∧
      (∀ s ≥ a n + R, dist (p n s) inp < θ) ∧
      (∀ s ∈ Icc R (a n - R), dist (p n s) middle < θ) := by
  let a' : ℕ → ℝ := fun n ↦ max (a n) 0
  have heq : a' =ᶠ[atTop] a :=
    (ha.eventually (eventually_ge_atTop 0)).mono fun n hn ↦ max_eq_left hn
  have ha' : Tendsto a' atTop atTop := ha.congr' heq.symm
  let c : Fin 2 → ℕ → ℝ := fun i n ↦ if i = 0 then 0 else a' n
  let lev : Fin 2 → ℝ → X := fun i ↦ if i = 0 then central else endpoint
  let r : Fin 2 → X := fun i ↦ if i = 0 then middle else inp
  have hk : ∀ n, c (0 : Fin 2) n = 0 := by simp [c]
  have hmono : ∀ n, Monotone (fun i ↦ c i n) := by
    intro n i j hij
    by_cases h : i = j
    · subst j
      exact le_rfl
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    change 0 ≤ a' n
    exact le_max_right _ _
  have hdiv : ∀ i j : Fin 2, i < j →
      Tendsto (fun n ↦ c j n - c i n) atTop atTop := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    change Tendsto (fun n ↦ a' n - (0 : ℝ)) atTop atTop
    simpa only [sub_zero] using ha'
  have hneck : ∀ b : Bool, ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then 0 < s else s < 0) → (∀ i, R ≤ |s - c i n|) →
      ∃ x ∈ F b, dist (p n s) x < ε := by
    intro b ε hε
    obtain ⟨R,hR⟩ := hnear b ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, heq] with n hn he s hs hfar
    exact hn s hs (by simpa [c] using hfar (0 : Fin 2))
      (by simpa [c, he] using hfar (1 : Fin 2))
  have hr : ∀ i : Fin 2, r i ∈ F (decide ((0 : Fin 2) ≤ i)) := by
    intro i
    fin_cases i
    · simpa [r] using hmiddle
    · simpa [r] using hinp
  have htop : ∀ i : Fin 2, Tendsto (lev i) atTop (𝓝 (r i)) := by
    intro i
    fin_cases i
    · simpa [lev, r] using hcentral_in
    · simpa [lev, r] using hendpoint_in
  have hconv : ∀ i : Fin 2, ∃ R : ℝ, ∀ s ≥ R,
      Tendsto (fun n ↦ p n (c i n + s)) atTop (𝓝 (lev i s)) := by
    intro i
    fin_cases i
    · exact ⟨0, fun s _ ↦ by simpa [c, lev] using hcentral s⟩
    · refine ⟨0, fun s _ ↦ ?_⟩
      have h := (hendpoint s).congr' (heq.mono fun n hn ↦
        congrArg (fun t ↦ p n (t + s)) hn.symm)
      simpa [c, lev] using h
  obtain ⟨R₀,hR₀,h⟩ := eventual_neck_closeness_of_signed_chord_readings
    p hp c (0 : Fin 2) hk hmono hdiv F hsep hneck lev r hr htop hconv
    hout hinp hpout hpinp θ hθ
  refine ⟨R₀,hR₀,fun R hR ↦ ?_⟩
  filter_upwards [h R hR, heq] with n hn he
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [c, he] using hn.1 (0 : Fin 1)
  · simpa [c] using hn.2.1
  · simpa [c, he] using hn.2.2.1
  · simpa [c, r, he] using hn.2.2.2 (0 : Fin 1)

end JainFirst.Unconditional.ContinuationPreglueCloseness
