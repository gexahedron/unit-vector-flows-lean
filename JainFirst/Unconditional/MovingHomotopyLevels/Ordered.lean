module

public import JainFirst.Unconditional.MovingHomotopyLevels.Maximal
public import JainFirst.Unconditional.MovingHomotopyLevels.Budget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CommonLevelSubsequence

/-! Order the two kinds of levels by their original longitudinal coordinates. All extraction properties are stated on one final subsequence. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage Floer Extraction.SmallEnergy

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

variable {ι : Type} {a : ι → ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

variable [Fintype ι]

/-- Every prescribed profile and autonomous profile belongs to the same
exhaustive family. The ordering is a bijection onto all labels. -/
def Ordered (a : ι → ℕ → ℝ) (P : (ℕ → ℕ) → (ℕ → ℝ) → Prop)
    (Q : ι → (ℕ → ℕ) → Prop) (mass : ℕ → ℝ → ℝ) (χ B : ℝ) : Prop :=
  ∃ (N : ℕ) (F : Extra a P N) (e : Fin (Fintype.card (ι ⊕ Fin N)) ≃ (ι ⊕ Fin N)),
    (N : ℝ) * χ ≤ B ∧ (∀ i, Q i F.seq) ∧ Exhausts mass F ∧
    (∀ n i j, i < j → F.all (e i) n < F.all (e j) n) ∧
    ∀ i j, i < j → Tendsto (fun n ↦ F.all (e j) n - F.all (e i) n) atTop atTop

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low high : ℕ → ChordInterval → Set M} {x y : ℕ → C(ChordInterval, M)}

theorem ordered (u : ∀ n, ContinuationStrip (D n) (low n) (high n) (x n) (y n))
    (Q : ι → (ℕ → ℕ) → Prop) (mass : ℕ → ℝ → ℝ) {χ B : ℝ}
    (hχ : 0 < χ) (hB : ∀ n, (u n).energy ≤ B)
    (ha : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    (hQ : ∀ i σ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ Q i (σ ∘ τ))
    (hQkeep : ∀ i σ τ, StrictMono σ → StrictMono τ → Q i σ → Q i (σ ∘ τ))
    (hPay : ∀ σ s, P σ s → Pays u χ σ s)
    (hKeep : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hRealize : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ,
      Far a σ s → ∀ d > (0 : ℝ), (∀ᶠ n in atTop, d ≤ mass (σ n) (s n)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ)) :
    Ordered a P Q mass χ B := by
  classical
  obtain ⟨N,F,hN,hRes⟩ :=
    maximal (P := P) (a := a) mass hχ
      (fun G ↦ G.budget u hB fun i ↦ hPay _ _ (G.profile i)) hKeep hRealize
  obtain ⟨σ,e,hσ,hord,hlim⟩ := separated_centres_ordered_subsequence F.all (fun i j h ↦ F.separated ha j i (Ne.symm h))
  obtain ⟨τ,hτ,hm,hq⟩ :=
    exists_common_level_subsequence_from Finset.univ (Q := Q) (F.seq ∘ σ)
      (F.mono.comp hσ) (fun i _ ↦ hQkeep i) (fun i _ ↦ hQ i)
  let ν := σ ∘ τ
  have hν := hσ.comp hτ
  let G : Extra a P N := ⟨F.seq ∘ ν,hm,fun i ↦ F.c i ∘ ν,
    fun i j h ↦ (F.sep i j h).comp hν.tendsto_atTop,
    fun i j ↦ (F.far i j).comp hν.tendsto_atTop,
    fun i ↦ hKeep _ _ F.mono hν _ (F.profile i)⟩
  have hall (i : ι ⊕ Fin N) (n : ℕ) : G.all i n = F.all i (ν n) := by cases i <;> rfl
  refine ⟨N,G,e,hN,fun i ↦ hq i (Finset.mem_univ _),?_,?_,?_⟩
  · intro d hd
    obtain ⟨R,hR,hr⟩ := hRes d hd
    refine ⟨R,hR,(hν.tendsto_atTop.eventually hr).mono ?_⟩
    intro n hn s hs
    exact hn s fun i ↦ (hall i n) ▸ hs i
  · intro n i j hij
    rw [hall,hall]
    exact hord (τ n) i j hij
  · intro i j hij
    simp_rw [hall]
    exact (hlim i j hij).comp hτ.tendsto_atTop

end JainFirst.Unconditional.MovingHomotopyLevels
