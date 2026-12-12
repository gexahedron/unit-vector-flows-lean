module

public import JainFirst.Unconditional.ContinuationChordMatching.Neck
public import JainFirst.Unconditional.ContinuationChordMatching.Generic

/-! A finite set of full chords has disjoint small neighbourhoods. Continuity from the far endpoint fixes one chord on the entire ray, uniformly along the sequence. -/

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


open JainFirst.Unconditional.ContinuationChordMatching

variable {X : Type*} [MetricSpace X]

def UniformEnd (b : Bool) (a : ℕ → ℝ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
    (if b then R ≤ s else s ≤ -R) → dist (a n s) x < ε

theorem uniform_of_separated (b : Bool) (a : ℕ → ℝ → X) (x : X)
    (ha : ∀ n, Continuous (a n))
    (hend : ∀ n, Tendsto (a n) (if b then atTop else atBot) (𝓝 x))
    {F : Set X} (hF : F.Finite) (hx : x ∈ F)
    (hnear : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      (if b then R ≤ s else s ≤ -R) → ∃ y ∈ F, dist (a n s) y < ε) :
    UniformEnd b a x := by
  intro ε hε
  obtain ⟨ρ,hρ,hsep⟩ := exists_pos_separation_of_finite hF
  let δ := min ε (ρ/2)
  have hd : 0 < δ := lt_min hε (half_pos hρ)
  have hs : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → 2 * δ ≤ dist p q := by
    intro p hp q hq hne
    exact le_trans (by linarith [show δ ≤ ρ/2 from min_le_right _ _]) (hsep p hp q hq hne)
  obtain ⟨R,hR⟩ := hnear δ hd
  refine ⟨R, ?_⟩
  filter_upwards [hR] with n hn s hs'
  obtain ⟨y,hy,hsy⟩ := hn s hs'
  have he := (hend n).eventually (ball_mem_nhds x hd)
  have hxy : x = y := by
    cases b with
    | false =>
      obtain ⟨t,ht,htx⟩ := ((eventually_le_atBot s).and he).exists
      exact eq_of_continuous_path_near (ha n) ht hs
        (fun r hr ↦ hn r (le_trans hr.2 hs')) hx hy (mem_ball.mp htx) hsy
    | true =>
      obtain ⟨t,ht,htx⟩ := ((eventually_ge_atTop s).and he).exists
      exact (eq_of_continuous_path_near (ha n) ht hs
        (fun r hr ↦ hn r (le_trans hs' hr.1)) hy hx hsy (mem_ball.mp htx)).symm
  rw [hxy]
  exact hsy.trans_le (min_le_left _ _)

end JainFirst.Unconditional.FixedContinuationFiniteness
