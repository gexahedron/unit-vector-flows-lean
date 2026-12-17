module

public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-! The native strip domain, separated from geometric strip data. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Topology

namespace JainFirst.Floer

/-- The parameter interval of a chord. -/
abbrev ChordInterval := ↥(Icc (0 : ℝ) 1)

/-- The initial endpoint of a Hamiltonian chord. -/
abbrev chordStart : ChordInterval := ⟨0, by simp⟩
/-- The terminal endpoint of a Hamiltonian chord. -/
abbrev chordFinish : ChordInterval := ⟨1, by simp⟩

/-- Clamp an extended parameter to the chord interval. -/
abbrev chordParameter (t : ℝ) : ChordInterval := projIcc 0 1 zero_le_one t

/-- The interior of the infinite strip as a subset of the real coordinate plane. -/
abbrev openStrip : Set (ℝ × ℝ) := {z | z.2 ∈ Ioo (0 : ℝ) 1}

/-- The infinite strip including its two Lagrangian sides. -/
abbrev closedStrip : Set (ℝ × ℝ) := {z | z.2 ∈ Icc (0 : ℝ) 1}

/-- Almost every point for the restricted strip measure lies in its interior. -/
theorem openStrip_ae : ∀ᵐ z ∂(volume.restrict openStrip), z ∈ openStrip :=
  ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet)

/-- An increasing smooth parameter sends the infinite length coordinate into the open
interval. Its limits at negative and positive infinity are the two endpoints. -/
def stripParameter (s : ℝ) : ChordInterval :=
  ⟨(1 + s / Real.sqrt (1 + s ^ 2)) / 2, by
    have ha : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hb : (Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have habs : |s| < Real.sqrt (1 + s ^ 2) := by
      by_contra! h
      have hs := sq_le_sq' (show -|s| ≤ Real.sqrt (1 + s ^ 2) from
        (neg_nonpos.mpr (abs_nonneg s)).trans ha.le) h
      rw [sq_abs] at hs
      linarith
    have hs0 : -1 < s / Real.sqrt (1 + s ^ 2) :=
      (lt_div_iff₀ ha).2 (by linarith [(abs_lt.mp habs).1])
    have hs1 : s / Real.sqrt (1 + s ^ 2) < 1 :=
      (div_lt_iff₀ ha).2 (by simpa using (abs_lt.mp habs).2)
    exact ⟨by linarith, by linarith⟩⟩

variable {M : Type} [TopologicalSpace M]

/-- Pull a compactified map back to the strip coordinates. -/
def stripMap (u : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) : M :=
  u (stripParameter z.1, chordParameter z.2)

end JainFirst.Floer
