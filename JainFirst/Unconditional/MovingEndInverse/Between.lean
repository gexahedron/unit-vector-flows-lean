module

public import JainFirst.Unconditional.MovingEndInverse.Matched
public import JainFirst.Unconditional.MovingEndInverse.Quiet
public import JainFirst.Unconditional.MovingHomotopyLevels.Region

/-! Exhaustion gives a quiet subsequence at any alleged gap in a neck. -/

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

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable {input output : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) input output)
  {ι : Type} [Fintype ι] {a : ι → ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}
  {N : ℕ} (F : Extra a P N)

local notation "observed" => mass (D := D) (low := low) (x := fun _ ↦ input)
  (y := fun _ ↦ output) u
local notation "still" => Quiet (D := D) (low := low) (x := fun _ ↦ input)
  (y := fun _ ↦ output) u

theorem quiet_of_far (hE : Exhausts observed F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ} (hfar : Far F.all φ s) :
    still (F.seq ∘ φ) s := by
  intro r ε hε
  obtain ⟨R,_,hR⟩ := hE ε hε
  have hh : ∀ᶠ n in atTop, ∀ i, R + |r| ≤ |s n - F.all i (φ n)| :=
    eventually_all.2 fun i ↦ (hfar i).eventually (eventually_ge_atTop _)
  filter_upwards [hφ.tendsto_atTop.eventually hR,hh] with n hn hm
  refine hn _ fun i ↦ ?_
  have h := abs_sub (s n + r - F.all i (φ n)) r
  rw [show s n + r - F.all i (φ n) - r = s n - F.all i (φ n) by ring] at h
  linarith [hm i]

theorem near_of_exhausts {ι' : Type} (e : ι' ≃ ι ⊕ Fin N)
    (hE : Exhausts observed F) {T : ℕ → ℝ} (hSel : Selects T a)
    {paths : Set C(ChordInterval,M)}
    (hread : ∀ σ a' b, Region (T ∘ σ) a' b → still σ a' →
      ∃ (τ : ℕ → ℕ) (p : C(ChordInterval,M)), p ∈ paths ∧
        Tendsto (fun n ↦ slice (u (σ (τ n))) (a' (τ n))) atTop (𝓝 p)) :
    NearBetween u F.seq (fun i ↦ F.all (e i)) paths := by
  intro ε hε
  by_contra hb
  push Not at hb
  obtain ⟨φ,hφ,hp⟩ := extraction_forall_of_frequently fun n : ℕ ↦ hb (n:ℝ)
  choose s hf hd using hp
  have hfar : Far F.all φ s := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact tendsto_atTop_mono (fun n ↦ hf n j) tendsto_natCast_atTop_atTop
  have hq := quiet_of_far u F hE hφ hfar
  obtain ⟨τ,b,hτ,hr⟩ := hSel (F.seq ∘ φ) (F.mono.comp hφ) s (fun i ↦ hfar (.inl i))
  obtain ⟨ρ,p,hp,ht⟩ := hread (F.seq ∘ φ ∘ τ) (s ∘ τ) b hr (hq.keep hτ)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.1 ht ε hε).exists
  exact hn.not_ge (hd (τ (ρ n)) p hp)

end JainFirst.Unconditional.MovingEndInverse
