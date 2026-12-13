module

public import JainFirst.Unconditional.CompactRelativeLevels.Gap
public import JainFirst.Unconditional.MovingHomotopyLevels.Region
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedSelectedCompact
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactTailGap

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage

import all JainFirst.StripCompactnessRescaling

/-! The energy gap is measured for the original physical strip after recovering
both complete chords of its autonomous limit. -/

@[expose] public noncomputable section

open Bundle MeasureTheory Filter Function TopologicalSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeLevels

open CompactHomotopyEquationPassage MovingHomotopyLevels ContinuationCentralEquationPassage
  ContinuationEndWindowPassage Extraction.SmallEnergy EquationPassage

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy CompactHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000

open Floer.V4 StripCompactness NativeInterface.V2

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)


def EndCost (P : StripData form) (L U : Set M) : Prop :=
  Finite (HamiltonianChord P L U) ∧ ∃ η > 0, CompactNativeTailCost P L U η

theorem limit_cost {P : StripData form} {L U : Set M}
    (hL : IsCompact L) (hU : IsClosed U) (h : EndCost P L U) :
    ∃ η > 0, ∀ χ < η, LimitGap P L U univ χ := by
  obtain ⟨hf,η,hη,hcost⟩ := h
  refine ⟨η,hη,?_⟩
  intro χ hχ v hv _ h₀ h₁ hEq hInt hH hp
  obtain ⟨R,C,r,hC,hr,hH⟩ := hH
  have hw := compact_gauged_tail_width_of_native P hv hEq hInt hC hr hH
  obtain ⟨i,o,u,_,_,_,hE⟩ := exists_compact_hamiltonian_strip_of_unpunctured_limit P
    (sphereProductForm_isSymplectic (Dart E)) hL hU hf hv hEq
    (fun z hz ↦ h₀ z (by change z.im ∈ Icc (0 : ℝ) 1; simp [hz]) hz)
    (fun z hz ↦ h₁ z (by change z.im ∈ Icc (0 : ℝ) 1; simp [hz]) hz) hInt hw
  have hn := compact_tail_nonstationary_of_energy_pos u (hE.symm ▸ hp)
  exact (hχ.trans_le (hcost i o u hn)).trans_eq hE

end JainFirst.Unconditional.CompactRelativeLevels
