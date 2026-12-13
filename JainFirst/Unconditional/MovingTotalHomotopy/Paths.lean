module
public import JainFirst.Floer.ContinuationZeroEnergy

public import JainFirst.Unconditional.MovingEndInverse.Vanishing
import all JainFirst.StripCompactnessRescaling

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Delete stationary intermediate levels while retaining both full exterior paths. -/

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


variable {n : ℕ} (X : Fin (n+1) → Layer form) {i o : C(ChordInterval,M)}

theorem Layer.stationary_path (v : Layer form) (h : v.strip.energy = 0) :
    v.output = v.input := by
  ext t
  exact (v.strip.map_eq_output_of_energy_eq_zero h (chordFinish,t)).symm.trans (v.strip.atInput t)

private def pathAt (k : ℕ) : C(ChordInterval,M) :=
  if h : k < n+1 then (X ⟨k,h⟩).output else (X (Fin.last n)).input

private theorem pathAt_left (j : Fin (n+1)) :
    pathAt X j.val = (X j).output := dite_eq_left j.isLt

private theorem pathAt_right (h : Fits X i o) (j : Fin (n+1)) :
    pathAt X (j.val+1) = (X j).input := by
  by_cases hj : j.val < n
  · exact (pathAt_left X (Fin.succ ⟨j.val,hj⟩)).trans (h.2.2 ⟨j.val,hj⟩).symm
  have he : j = Fin.last n := Fin.ext (by simp; omega)
  rw [he]
  exact dite_eq_right (lt_irrefl _)

private theorem stationary_run (h : Fits X i o) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n+1)
    (hz : ∀ t : Fin (n+1), a ≤ t.val → t.val < b → (X t).strip.energy = 0) :
    pathAt X a = pathAt X b := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ k ha ih =>
    let t : Fin (n+1) := ⟨k,hb⟩
    exact (ih (Nat.le_of_succ_le hb) fun j ha hj ↦ hz j ha (Nat.lt_succ_of_lt hj)).trans
      ((pathAt_left X t).trans (((X t).stationary_path (hz t ha (lt_add_one _))).trans
        (pathAt_right X h t).symm))

theorem pair_paths (h : Fits X i o) {j r : Fin (n+1)} (hj : j < r)
    (hz : ∀ t, t ≠ j → t ≠ r → (X t).strip.energy = 0) :
    (X j).output = o ∧ (X j).input = (X r).output ∧ (X r).input = i := by
  have h₀ := stationary_run X h 0 j.val (Nat.zero_le _) j.isLt.le
    (fun t _ ht ↦ hz t (ne_of_lt (show t < j from ht)) (ne_of_lt (lt_trans (show t < j from ht) hj)))
  have h₁ := stationary_run X h (j.val+1) r.val hj r.isLt.le
    (fun t ha hb ↦ hz t (ne_of_gt (show j < t from ha)) (ne_of_lt (show t < r from hb)))
  have h₂ := stationary_run X h (r.val+1) (n+1) r.isLt le_rfl
    (fun t ha _ ↦ hz t (ne_of_gt (lt_trans hj (show r < t from ha))) (ne_of_gt (show r < t from ha)))
  refine ⟨(pathAt_left X j).symm.trans (h₀.symm.trans ((pathAt_left X 0).trans h.1)),
    (pathAt_right X h j).symm.trans (h₁.trans (pathAt_left X r)),
    (pathAt_right X h r).symm.trans (h₂.trans ((pathAt_right X h (Fin.last n)).trans h.2.1))⟩

theorem pair_energy (j r : Fin (n+1)) (h : j ≠ r)
    (hz : ∀ t, t ≠ j → t ≠ r → (X t).strip.energy = 0) :
    ∑ t, (X t).strip.energy = (X j).strip.energy + (X r).strip.energy := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  exact congrArg (· + (X r).strip.energy)
    (Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      fun t ht htj ↦ hz t htj (Finset.mem_erase.mp ht).1)

end JainFirst.Unconditional.MovingEndInverse
