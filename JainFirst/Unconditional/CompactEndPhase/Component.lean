module

public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit

/-! The physical translation is fixed by the side of the autonomous component. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndResidual
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
variable {E : Type} [Fintype E]
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "Target" => (Dart E → UnitSphere)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

variable {R : RoundTrip E} {δ : ℝ} (m : NondegenerateEnd R.base R.lower R.upper)


namespace Breaking

def orbitInput : Breaking R → R.Outer
  | .neg _ _ _ x _ _ _ => x
  | .pos _ _ _ _ y _ _ => y

def orbitOutput : Breaking R → R.Outer
  | .neg _ _ _ _ y _ _ => y
  | .pos _ _ _ x _ _ _ => x

def orbit : (e : Breaking R) → Strip R.base e.orbitInput e.orbitOutput
  | .neg _ _ _ _ _ _ u => u
  | .pos _ _ _ _ _ _ u => u

def phaseShift (e : Breaking R) (L : ℝ) : ℝ :=
  match e with
  | .neg .. => L
  | .pos .. => -L

/-- On the fixed window the original component appears exactly in its chosen parametrization. -/
theorem late_component (e : Breaking R) (B : ℝ) :
    ∀ᶠ L in atTop, ∀ z ∈ componentPhaseWindow B,
      stripMap (e.preglue m L) (z - (e.phaseShift L,0)) = stripMap e.orbit.map z := by
  cases e with
  | neg t ht i x y w u =>
    obtain ⟨L₀,_,h⟩ := exists_negativeBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity) (tails R t).1
    filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (2*(B+1))] with L hL hB
    rintro ⟨s,t'⟩ hz
    obtain ⟨hz',hp⟩ := componentPhaseWindow_negative_plateau hB hz
    change stripMap (negativeBreakingPreglue (CompactCompositionError.coordinates m x) w u L)
      ((s,t') - (L,0)) = stripMap u.map (s,t')
    rw [Prod.mk_sub_mk,sub_zero,(h.at_length L hL).beyond _ hz' hp]
    simp
  | pos t ht o x y w u =>
    obtain ⟨L₀,_,h⟩ := exists_positiveBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity) (tails R t).2
    filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (2*(B+1))] with L hL hB
    rintro ⟨s,t'⟩ hz
    obtain ⟨hz',hp⟩ := componentPhaseWindow_positive_plateau hB hz
    change stripMap (positiveBreakingPreglue (CompactCompositionError.coordinates m x) w u L)
      ((s,t') - (-L,0)) = stripMap u.map (s,t')
    rw [Prod.mk_sub_mk,sub_zero,sub_neg_eq_add,(h.at_length L hL).beyond _ hz' hp]
    simp

end Breaking

end JainFirst.Unconditional.CompactEndResidual
