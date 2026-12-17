module

public import JainFirst.Unconditional.MovingHomotopyLevels.Centres

/-! Count disjoint fixed footprints using the exact density of each original solution. Both the equation and the boundary tracks may vary. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage Floer Extraction.SmallEnergy

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

variable {ι : Type} {a : ι → ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low high : ℕ → ChordInterval → Set M} {x y : ℕ → C(ChordInterval, M)}

/-- A fixed bounded measurable footprint accounts for a definite amount
of energy on each sufficiently late strip. -/
def Pays (u : ∀ n, ContinuationStrip (D n) (low n) (high n) (x n) (y n))
    (χ : ℝ) (σ : ℕ → ℕ) (s : ℕ → ℝ) : Prop :=
  ∃ (W : Set R2) (R : ℝ), MeasurableSet W ∧ W ⊆ closedStrip ∧ (∀ q ∈ W, |q.1| ≤ R) ∧
    ∀ᶠ n in atTop, χ ≤ ∫ q in W, continuationDensity (D (σ n)) (u (σ n)).map (q + (s n,0))

theorem Pays.keep {u : ∀ n, ContinuationStrip (D n) (low n) (high n) (x n) (y n)}
    {χ : ℝ} {σ τ : ℕ → ℕ} {s : ℕ → ℝ} (h : Pays u χ σ s) (hτ : StrictMono τ) :
    Pays u χ (σ ∘ τ) (s ∘ τ) := by
  obtain ⟨W,R,hW,hS,hR,hm⟩ := h
  exact ⟨W,R,hW,hS,hR,hτ.tendsto_atTop.eventually hm⟩

theorem Extra.budget {N : ℕ} (F : Extra a P N)
    (u : ∀ n, ContinuationStrip (D n) (low n) (high n) (x n) (y n))
    {χ B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (hp : ∀ i, Pays u χ F.seq (F.c i)) : (N : ℝ) * χ ≤ B := by
  classical
  choose W R hW hS hR hm using hp
  obtain ⟨n,hcost,hsep⟩ := ((eventually_all.2 hm).and
    (shiftedContinuationWindows_eventually_pairwise_disjoint F.c W R hR F.sep)).exists
  let k := F.seq n
  let V (i : Fin N) := shiftedContinuationWindow (F.c i n) (W i)
  have hV (i : Fin N) : V i ⊆ closedStrip :=
    shiftedContinuationWindow_subset_closedStrip _ (hS i)
  calc
    (N : ℝ) * χ = ∑ _ : Fin N, χ := by simp
    _ ≤ ∑ i, ∫ q in V i, continuationDensity (D k) (u k).map q := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show V i = shiftedContinuationWindow (F.c i n) (W i) from rfl, ← shiftedContinuationWindow_integral]
        exact hcost i
    _ ≤ B := by
        rw [← integral_iUnion_fintype
          (fun i ↦ shiftedContinuationWindow_measurable (F.c i n) (hW i)) hsep
          (fun i ↦ (continuationDensity_integrable_closed (u k)).mono_set (hV i))]
        exact (continuation_window_energy_le (u k) (iUnion_subset hV)).trans (hB k)

end JainFirst.Unconditional.MovingHomotopyLevels
