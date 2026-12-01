module

public import JainFirst.Floer.StripDomain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! The literal native weighted strip completion, with no geometric chart imports. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-ended weighted jets in the genuine strip coordinates. -/
def stripJet (δ : ℝ) (ξ : ℝ × ℝ → E) (z : ℝ × ℝ) : E × E × E :=
  Real.exp (δ * |z.1|) • (ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
    fderivWithin ℝ ξ Floer.closedStrip z (0, 1))

/-- Smooth compactly supported curved-boundary strip jets. -/
def stripCore (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) (p : ℝ≥0∞) :
    Set (Lp (E × E × E) p (volume.restrict Floer.openStrip)) :=
  {v | ∃ ξ : ℝ × ℝ → E, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
    HasCompactSupport ξ ∧ (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) ∧
    (v : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ}

/-- Actual two-ended strip completion in the fixed raw jet norm. -/
def StripW1p (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (E × E × E) p (volume.restrict Floer.openStrip)) :=
  (Submodule.span ℝ (stripCore δ planes p)).topologicalClosure

/-- Actual equation target in the same cylindrical coordinates. -/
abbrev StripLp (p : ℝ≥0∞) := Lp E p (volume.restrict Floer.openStrip)

end JainFirst.NativeInterface.V2
