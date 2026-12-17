module

public import JainFirst.Unconditional.CompactCompositionError.Uniform
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The actual fixed-state derivatives cut out the two rigid fibres. Their dependent product over the identical parametrized middle chord gives the full composition carrier, with no quotient of either component. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Unconditional.ContinuationBreakingFrames
set_option synthInstance.maxHeartbeats 260000
variable {E : Type} [Fintype E]
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Amb" => (Dart E → Vec3)
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

namespace RoundTrip

variable (R : RoundTrip E) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [ProperSpace Z] (δ : ℝ)

/-- The retained left fibre is the original selected forward member at state index zero. -/
def RigidLeft (x : R.Middle) (o : R.Outer) :=
  {u : R.Left x o // AtIndex (Z := Z) (family := R.forward.family) (a := R.bf)
    R.transverse.low R.transverse.high δ u 0}

/-- The retained right fibre is the original selected return member at state index zero. -/
def RigidRight (i : R.Outer) (x : R.Middle) :=
  {v : R.Right i x // AtIndex (Z := Z) (family := R.reverse.family) (a := R.br)
    R.transverse.low R.transverse.high δ v 0}

abbrev RigidPairs :=
  Σ i : R.Outer, Σ x : R.Middle, Σ o : R.Outer,
    R.RigidLeft Z δ x o × R.RigidRight Z δ i x

def matchedPair (p : R.RigidPairs Z δ) : R.Matched where
  input := p.1
  chord := p.2.1
  output := p.2.2.1
  left := p.2.2.2.1.val
  right := p.2.2.2.2.val

theorem finite_rigidPairs [Finite R.Outer] [Finite R.Middle]
    [∀ x o, Finite (R.RigidLeft Z δ x o)] [∀ i x, Finite (R.RigidRight Z δ i x)] :
    Finite (R.RigidPairs Z δ) := by
  unfold RigidPairs
  infer_instance

end RoundTrip

/-- Only the three based round trips are used. Given the finite one-way
rigid fibres, take their product over complete middle chords and
obtain a single neck threshold for every pair. -/
theorem three_based_composition (R : Fin 3 → RoundTrip E)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    {δ : ℝ} (hδ : 0 < δ)
    [∀ j, Finite (R j).Outer] [∀ j, Finite (R j).Middle]
    [∀ j x o, Finite ((R j).RigidLeft Z δ x o)]
    [∀ j i x, Finite ((R j).RigidRight Z δ i x)] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ j, ∀ p : (R j).RigidPairs Z δ,
      ((R j).matchedPair Z δ p).Small δ ε T := by
  let _ : ∀ j, Finite ((R j).RigidPairs Z δ) := fun j ↦ (R j).finite_rigidPairs Z δ
  exact uniform_compact_composition R (P := fun j ↦ (R j).RigidPairs Z δ)
    (fun j ↦ (R j).matchedPair Z δ) hδ hε

end JainFirst.Unconditional.CompactCompositionError
