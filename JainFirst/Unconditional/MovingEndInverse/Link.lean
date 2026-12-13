module

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Matching the clock at every junction on the split and unsplit lists. -/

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

open MovingTransitionIntegral
variable {A : ContinuationData form} {l : ChordInterval → Set M}
  {P : StripData form} {L₀ L₁ : Set M} {ρ : ℝ → ℝ} {r s : ℝ} {X : Layer form}

theorem LegAt.labels (h : LegAt A l P L₀ L₁ U ρ r s X) :
    X.start = r ∧ X.finish = s := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem LegAt.coefficients (h : LegAt A l P L₀ L₁ U ρ r s X) :
    X.data = A ∧ X.clock = ρ := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem EndAt.labels (h : EndAt P L₀ U r X) :
    X.start = r ∧ X.finish = r := LegAt.labels h

variable {n : ℕ} {Y : Fin (n+1) → Layer form} {d : Bool}

theorem linked_from_labels (a : Fin (n+2) → ℝ) (ha : a 0 = r)
    (hb : a (Fin.last (n+1)) = r)
    (h : ∀ i, (Y i).start = a i.castSucc ∧ (Y i).finish = a i.succ) :
    Linked Y r :=
  ⟨(h 0).1.trans ha,(h _).2.trans hb,fun j ↦
    (h j.castSucc).2.trans (h j.succ).1.symm⟩

theorem linked_single {j : Fin (n+1)}
    (hj : (Y j).start = r ∧ (Y j).finish = r)
    (ha : ∀ i, i ≠ j → (Y i).start = r ∧ (Y i).finish = r) :
    Linked Y r := by
  apply linked_from_labels (fun _ ↦ r) rfl rfl
  intro i
  by_cases hi : i = j
  · subst i
    exact hj
  exact ha i hi

theorem linked_split {j k : Fin (n+1)} (hjk : j < k)
    (hj : (Y j).start = side d ∧ (Y j).finish = side (!d))
    (hk : (Y k).start = side (!d) ∧ (Y k).finish = side d)
    (ha : ∀ i, i ≠ j → i ≠ k →
      (Y i).start = side (if middle j k i then !d else d) ∧
      (Y i).finish = side (if middle j k i then !d else d)) :
    Linked Y (side d) := by
  refine linked_from_labels (label d j k) ?_ ?_ ?_
  · simp [label]
  · simp only [label,Fin.val_last]
    rw [ite_eq_right (by omega)]
  intro i
  by_cases hi : i = j
  · subst i
    simpa [label,show j.val+1 ≤ k.val by omega] using hj
  by_cases hi' : i = k
  · subst i
    simpa [label,show j.val < k.val by omega] using hk
  rw [label_rest d hi hi',label_middle d hi hi']
  exact ha i hi hi'

end JainFirst.Unconditional.MovingEndInverse
