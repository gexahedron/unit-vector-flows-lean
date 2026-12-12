module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MaximalEscapingCentres
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentres

/-! A finite collection of prescribed translates is retained without charge. The auxiliary family consists only of additional levels. No origin is imposed in the two-window case. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage Floer Extraction.SmallEnergy

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

/-- A centre escapes every prescribed translate on the same sequence. -/
def Far {ι : Type} (a : ι → ℕ → ℝ) (σ : ℕ → ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ i, Tendsto (fun n ↦ |s n - a i (σ n)|) atTop atTop

/-- Only the autonomous translates count towards the budget. -/
structure Extra {ι : Type} (a : ι → ℕ → ℝ) (P : (ℕ → ℕ) → (ℕ → ℝ) → Prop) (N : ℕ) where
  seq : ℕ → ℕ
  mono : StrictMono seq
  c : Fin N → ℕ → ℝ
  sep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop
  far : ∀ i, Far a seq (c i)
  profile : ∀ i, P seq (c i)

variable {ι : Type} {a : ι → ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

variable {N : ℕ}

/-- Both sorts of centres in the original coordinates. -/
def Extra.all (F : Extra a P N) : ι ⊕ Fin N → ℕ → ℝ :=
  Sum.elim (fun i ↦ a i ∘ F.seq) F.c

theorem Extra.separated (F : Extra a P N)
    (ha : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop) :
    ∀ i j, i ≠ j → Tendsto (fun n ↦ |F.all i n - F.all j n|) atTop atTop := by
  rintro (i|i) (j|j) hij
  · exact (ha i j (fun h ↦ hij (congrArg Sum.inl h))).comp F.mono.tendsto_atTop
  · change Tendsto (fun n ↦ |a i (F.seq n) - F.c j n|) atTop atTop
    simp_rw [abs_sub_comm (a i _)]
    exact F.far j i
  · exact F.far i j
  · exact F.sep i j (fun h ↦ hij (congrArg Sum.inr h))

/-- Add one escaping profile on a single refinement. -/
theorem Extra.extend (F : Extra a P N) {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hKeep : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    {s : ℕ → ℝ} (hgap : Far F.all ν s) (hP : P (F.seq ∘ ν) s) :
    Nonempty (Extra a P (N+1)) := by
  let c : Fin (N+1) → ℕ → ℝ := Fin.snoc (fun i ↦ F.c i ∘ ν) s
  have hc (i : Fin N) : c i.castSucc = F.c i ∘ ν := by simp [c]
  have hl : c (Fin.last N) = s := by simp [c]
  refine ⟨⟨F.seq ∘ ν,F.mono.comp hν,c,?_,?_,?_⟩⟩
  · intro i j
    refine Fin.lastCases ?_ (fun u ↦ ?_) i
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun v _ ↦ ?_) j
      simp only [hl,hc]
      exact hgap (.inr v)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun v huv ↦ ?_) j
      · simp only [hl,hc,abs_sub_comm _ (s _)]
        exact hgap (.inr u)
      · simp only [hc]
        exact (F.sep u v (fun h ↦ huv (congrArg Fin.castSucc h))).comp hν.tendsto_atTop
  · intro i
    refine Fin.lastCases ?_ (fun u ↦ ?_) i
    · rw [hl]
      exact fun j ↦ hgap (.inl j)
    · rw [hc]
      exact fun j ↦ (F.far u j).comp hν.tendsto_atTop
  · intro i
    refine Fin.lastCases ?_ (fun u ↦ ?_) i
    · rwa [hl]
    · rw [hc]
      exact hKeep _ _ F.mono hν _ (F.profile u)

end JainFirst.Unconditional.MovingHomotopyLevels
