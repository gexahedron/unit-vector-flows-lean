module
public import JainFirst.Unconditional.MovingTotalHomotopy.Rays
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape

/-! Continuity from compactness in a fixed uniform neighbourhood and uniqueness of every limit. -/

@[expose] public noncomputable section

open Filter Function Set Topology TopologicalSpace

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {Z B R : Type} [TopologicalSpace Z] {A : Set Z}


variable {M : Type} [MetricSpace M]

def LocalExtraction (A : Set Z) (τ : Z → ℝ) (p : Z → M) (ε : ℝ) : Prop :=
  ∀ (u : ℕ → A) (a b : ℝ), 0 < a → ∀ w : M,
    (∀ᶠ n in atTop, τ (u n).val ∈ Icc a b ∧ dist (p (u n).val) w ≤ ε) →
    ∃ (σ : ℕ → ℕ) (z : Z), StrictMono σ ∧ z ∈ A ∧
      Tendsto (fun n ↦ (u (σ n)).val) atTop (𝓝 z)

theorem extraction_continuous {τ : Z → ℝ} {p : Z → M} {ε : ℝ}
    (hex : LocalExtraction A τ p ε) {c : ℝ → Z} {r : ℝ}
    (hc : ∀ᶠ t in 𝓝 r, c t ∈ A)
    {a b : ℝ} (ha : 0 < a) {w : M}
    (hnear : ∀ᶠ t in 𝓝 r, τ (c t) ∈ Icc a b ∧ dist (p (c t)) w ≤ ε)
    (hu : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 r) → ∀ z ∈ A,
      Tendsto (c ∘ t) atTop (𝓝 z) → z = c r) :
    ContinuousAt c r := by
  refine tendsto_of_subseq_tendsto fun s hs ↦ ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually hc)
  let t (n : ℕ) := s (n+N)
  have ht : Tendsto t atTop (𝓝 r) := hs.comp (tendsto_add_atTop_nat N)
  let u (n : ℕ) : A := ⟨c (t n),hN _ (Nat.le_add_left N n)⟩
  obtain ⟨σ,z,hσ,hz,hl⟩ := hex u a b ha w (ht.eventually hnear)
  have he := hu (t ∘ σ) (ht.comp hσ.tendsto_atTop) z hz hl
  rw [he] at hl
  exact ⟨fun n ↦ σ n + N,hl⟩

end JainFirst.Unconditional.MovingTotalHomotopy
