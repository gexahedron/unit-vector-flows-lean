module
public import JainFirst.Unconditional.MovingTotalHomotopy.Follows
public import JainFirst.Unconditional.MovingTotalHomotopy.Rays
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Read the possible ends of a one-dimensional fibre from its time and compactified map. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Native.BlockG2

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {M : Type} [MetricSpace M]
variable {u v : C(ChordInterval × ChordInterval,M)}
  {c : ℝ → C(ChordInterval × ChordInterval,M)} {l r : ℝ → ℝ}

open JainFirst.Unconditional.ContinuationLimitUniqueness

variable {Z : Type} {τ : Z → ℝ} {p : Z → C(ChordInterval × ChordInterval,M)}
  {g g' : ℝ → Z}


inductive Shape (M : Type) [MetricSpace M] where
  | face
  | pair (u v : C(Square,M))
  | broken (b : Bool) (t : ℝ) (w v : C(Square,M))

def Matches (τ : Z → ℝ) (p : Z → C(Square,M)) (g : ℝ → Z) : Shape M → Prop
  | .face => Tendsto (τ ∘ g) atTop (𝓝 0)
  | .pair x y => (∀ᶠ R in atTop, τ (g R) = R) ∧ Tracks x y (p ∘ g) (fun R ↦ -R) id
  | .broken b t x y => 0 < t ∧ Tendsto (τ ∘ g) atTop (𝓝 t) ∧
      Follows (p ∘ g) b x y ∧ Moves y

def Related (x y : C(Square,M)) : Prop :=
  ∃ (w : ℕ → C(Square,M)) (a b : ℕ → ℝ) (B : ℝ),
    (∃ᶠ n in atTop, |b n - a n| ≤ B) ∧ CompactReading w a x ∧ CompactReading w b y

def SameEnd : Shape M → Shape M → Prop
  | .face, .face => True
  | .pair x y, .pair x' y' => x = x' ∧ y = y'
  | .broken b t x y, .broken b' t' x' y' => b = b' ∧ t = t' ∧ x = x' ∧ Related y y'
  | _, _ => False

theorem pair_gap : Tendsto (fun R : ℝ ↦ R - -R) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b/2)] with R hR
  linarith

theorem pair_time (h : ∀ᶠ R in atTop, τ (g R) = R) : Tendsto (τ ∘ g) atTop atTop :=
  tendsto_id.congr' (h.mono fun _ hr ↦ hr.symm)

theorem Follows.no_limit {b : Bool} (h : Follows c b u v) (hn : Moves v)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {w : C(Square,M)} :
    ¬ Tendsto (c ∘ s) atTop (𝓝 w) := by
  intro hw
  obtain ⟨e,he⟩ : ∃ e : CI, ∀ x : ℝ, Tendsto (fun n ↦ stripParameter
      (x + (signCentre b ∘ s) n)) atTop (𝓝 e) := by
    rcases centre_infinity b hs with ha|ha
    · exact ⟨chordStart,fun x ↦ stripParameter_tendsto_atBot.comp
        (tendsto_atBot_add_const_left _ x ha)⟩
    exact ⟨chordFinish,fun x ↦ stripParameter_tendsto_atTop.comp
      (tendsto_atTop_add_const_left _ x ha)⟩
  have heq (x : ℝ) (t : CI) : v (stripParameter x,t) = w (e,t) := by
    have hh := continuous_eval.continuousAt.tendsto.comp
      (hw.prodMk_nhds ((he x).prodMk_nhds (tendsto_const_nhds (x := t))))
    have hr := (h.readings hs).2.tendsto_at (q := (x,t.val)) t.property
    simp only [stripMap, Prod.fst_add, Prod.snd_add, add_zero,
      projIcc_of_mem zero_le_one t.property] at hr
    exact tendsto_nhds_unique hr hh
  obtain ⟨x,y,t,hh⟩ := hn
  exact hh ((heq x t).trans (heq y t).symm)

theorem Matches.escapes [TopologicalSpace Z] {A : Set Z} {k : Shape M} (h : Matches τ p g k)
    (ht : Continuous τ) (hp : Continuous p) (hpos : ∀ z ∈ A, 0 < τ z) :
    NoLimit A g := by
  intro s hs z hz hl
  have hτ : Tendsto ((τ ∘ g) ∘ s) atTop (𝓝 (τ z)) := (ht.tendsto z).comp hl
  cases k with
  | face =>
    rw [Matches] at h
    exact (hpos z hz).ne (tendsto_nhds_unique (h.comp hs) hτ)
  | pair x y =>
    rw [Matches] at h
    exact not_tendsto_nhds_of_tendsto_atTop ((pair_time h.1).comp hs) _ hτ
  | broken b t x y =>
    rw [Matches] at h
    exact h.2.2.1.no_limit h.2.2.2 hs ((hp.tendsto z).comp hl)

end JainFirst.Unconditional.MovingTotalHomotopy
