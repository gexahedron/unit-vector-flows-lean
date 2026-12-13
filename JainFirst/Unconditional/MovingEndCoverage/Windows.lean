module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Windows
public import JainFirst.Unconditional.ContinuationChordMatching.Generic

/-! On the three complementary intervals a path cannot switch between
distinct elements of a finite set of full chords. -/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.Unconditional.ContinuationPreglueCloseness
  JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {X : Type*} [MetricSpace X]

theorem end_windows
    (p : ℕ → ℝ → X) (hp : ∀ n, Continuous (p n))
    (left right : ℝ → X) (a b : ℕ → ℝ)
    (hgap : Tendsto (fun n ↦ b n - a n) atTop atTop)
    {F : Set X} (hF : F.Finite)
    {out middle inp : X} (ho : out ∈ F) (hm : middle ∈ F) (hi : inp ∈ F)
    (hLeft : ∀ R : ℝ, TendstoUniformlyOn (fun n s ↦ p n (a n + s)) left
      atTop (Icc (-R) R))
    (hRight : ∀ R : ℝ, TendstoUniformlyOn (fun n s ↦ p n (b n + s)) right
      atTop (Icc (-R) R))
    (hout : Tendsto left atBot (𝓝 out))
    (hlm : Tendsto left atTop (𝓝 middle))
    (hrm : Tendsto right atBot (𝓝 middle))
    (hin : Tendsto right atTop (𝓝 inp))
    (hpout : ∀ n, Tendsto (p n) atBot (𝓝 out))
    (hpin : ∀ n, Tendsto (p n) atTop (𝓝 inp))
    (hnear : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - a n| → R ≤ |s - b n| → ∃ x ∈ F, dist (p n s) x < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ s ≤ (a n+b n)/2-1, dist (p n s) (left (s - a n)) < ε) ∧
      (∀ s ≥ (a n+b n)/2+1, dist (p n s) (right (s - b n)) < ε) ∧
      (∀ s : ℝ, |s-(a n+b n)/2| ≤ 1 → dist (p n s) middle < ε) := by
  let q := fun n s ↦ p n (b n + s)
  let c := fun n ↦ a n - b n
  have hc : Tendsto c atTop atBot := by
    simpa only [c,comp_def,neg_sub] using tendsto_neg_atTop_atBot.comp hgap
  have hctrl (θ : ℝ) (hθ : 0 < θ) :
      ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ᶠ n in atTop,
        (∀ s ≤ a n - R, dist (p n s) out < θ) ∧
        (∀ s ≥ b n + R, dist (p n s) inp < θ) ∧
        (∀ s ∈ Icc (a n + R) (b n - R), dist (p n s) middle < θ) := by
    have hq : ∀ n, Continuous (q n) :=
      fun n ↦ (hp n).comp (continuous_const.add continuous_id)
    have hqL (s : ℝ) : Tendsto (fun n ↦ q n (c n + s)) atTop (𝓝 (left s)) := by
      refine ((hLeft |s|).tendsto_at (abs_le.mp (le_refl |s|))).congr ?_
      intro n
      simp only [q,c,show b n + (a n - b n + s) = a n + s by ring]
    have hqR (s : ℝ) : Tendsto (fun n ↦ q n s) atTop (𝓝 (right s)) :=
      (hRight |s|).tendsto_at (abs_le.mp (le_refl |s|))
    have hqN (sign : Bool) (η : ℝ) (hη : 0 < η) :
        ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ, (if sign then 0 < s else s < 0) →
          R ≤ |s| → R ≤ |s - c n| → ∃ x ∈ F, dist (q n s) x < η := by
      obtain ⟨R,hR⟩ := hnear η hη
      refine ⟨R, ?_⟩
      filter_upwards [hR] with n hn s _ hs hs'
      apply hn (b n + s)
      · rwa [show b n + s - a n = s - c n by unfold c; ring]
      · rwa [show b n + s - b n = s by ring]
    obtain ⟨R₀,hR₀,hR⟩ := negative_complementary_control q hq c hc (fun _ ↦ F)
      (fun _ ↦ exists_pos_separation_of_finite hF) hqN right left out middle inp
      ho hm hi hqR hqL hin hlm
      (fun n ↦ (hpout n).comp (tendsto_atBot_add_const_left _ (b n) tendsto_id))
      (fun n ↦ (hpin n).comp (tendsto_atTop_add_const_left _ (b n) tendsto_id)) θ hθ
    refine ⟨R₀,hR₀,fun R h ↦ ?_⟩
    filter_upwards [hR R h] with n hn
    obtain ⟨_,h₁,h₂,h₃⟩ := hn
    have he (s : ℝ) : q n (s - b n) = p n s := by unfold q; rw [show b n + (s - b n) = s by ring]
    simp only [c] at h₁ h₃
    refine ⟨fun s hs ↦ ?_,fun s hs ↦ ?_,fun s hs ↦ ?_⟩
    · rw [← he s]
      exact h₁ _ (by linarith)
    · rw [← he s]
      exact h₂ _ (by linarith)
    · rw [← he s]
      exact h₃ _ ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact twoLevel_comparison p left right a b out middle inp hgap hLeft hRight
    hout hlm hrm hin hctrl ε hε

end JainFirst.Unconditional.MovingEndCoverage
