module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-!
# Holding the neck fixed in the physical first jet

The accepted finite-readout coefficient theorem takes a parameter-independent
readout.  A relative moving readout is put in that form by retaining the neck
as one extra finite feature.  Its physical source derivative is zero: the
neck is a parameter, not a source coordinate.  The Hilbert parameters remain
external parameters and are never added to the finite background space.

This elementary adapter is used only to construct the prescribed-reference
identity chart.  It reuses the main fixed-readout coefficient analysis and
the finite-feature mechanism also used by the moving-section work in #173.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients

open Floer Floer.V4 NativeInterface.V2 Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))

variable {X E A P : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Put the finite neck in the feature argument of a fixed readout. -/
def neckReadout (q : ℝ × (X × E) → A) (p : (ℝ × X) × E) : A :=
  q (p.1.1, (p.1.2, p.2))

theorem contDiff_neckReadout {q : ℝ × (X × E) → A}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (neckReadout q) :=
  hq.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))

/-- The source clock ignores the neck feature. -/
def neckClock (clock : X → Point) (p : ℝ × X) : Point := clock p.2

theorem contDiff_neckClock {clock : X → Point}
    (hclock : ContDiff ℝ ∞ clock) : ContDiff ℝ ∞ (neckClock clock) :=
  hclock.comp contDiff_snd

/-- The lifted whole source jet has zero derivative in its neck component. -/
def neckJet (t : ℝ) (j : Jet(X)) : Jet(ℝ × X) :=
  ((t, j.1), (ContinuousLinearMap.inr ℝ ℝ X).comp j.2)

theorem contDiff_neckJet :
    ContDiff ℝ ∞ (fun p : ℝ × Jet(X) ↦ neckJet p.1 p.2) :=
  (contDiff_fst.prodMk contDiff_snd.fst).prodMk
    (contDiff_const.clm_comp contDiff_snd.snd)

/-- Duplicate only the real neck parameter into the finite feature jet. -/
def neckArgument (p : (ℝ × P) × (Jet(X) × E)) :
    (ℝ × P) × (Jet(ℝ × X) × E) :=
  (p.1, (neckJet p.1.1 p.2.1, p.2.2))

theorem contDiff_neckArgument :
    ContDiff ℝ ∞ (neckArgument (X := X) (E := E) (P := P)) :=
  contDiff_fst.prodMk
    (((contDiff_neckJet (X := X)).comp
      (contDiff_fst.fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd)

/-- The added feature is constant in the actual physical source derivative. -/
theorem neckJet_eq_actual
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (t : ℝ) (z : Point) (hz : z ∈ closedStrip) :
    neckJet t (χ z, fderivWithin ℝ χ closedStrip z) =
      ((t, χ z), fderivWithin ℝ (fun w : Point ↦ (t, χ w)) closedStrip z) := by
  apply Prod.ext rfl
  have hD := (hasFDerivWithinAt_const t z closedStrip).prodMk
    (hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  rw [hD.fderivWithin (JainFirst.Native.Slice.Block.uniqueDiffOn_closedStrip z hz)]
  ext v
  rfl

/-- Vertical differentiation of the lifted readout holds the neck fixed. -/
theorem vertical_neckReadout [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    (q : ℝ × (X × E) → A) (hq : ContDiff ℝ ∞ q)
    (t : ℝ) (ξ : X) (x : E) :
    vertical (neckReadout q) ((t, ξ), x) =
      vertical (fun p : X × E ↦ q (t, p)) (ξ, x) := by
  have hBig := hasFDerivAt_fiberDerivative (neckReadout q)
    ((contDiff_neckReadout hq).differentiable (by simp) ((t, ξ), x))
  have hSmall := hasFDerivAt_fiberDerivative (fun p : X × E ↦ q (t, p))
    ((hq.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (ξ, x))
  simpa only [vertical, fiberDerivative] using hBig.unique hSmall

/-- The lifted coefficient domain is exactly the fixed-neck domain.  In
particular, the source derivative slot introduces no domain condition. -/
theorem neckArgument_mem_domain_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    (q : ℝ × (X × E) → A) (hq : ContDiff ℝ ∞ q) (O : Set A)
    (p : ℝ × P) (j : Jet(X)) (x : E) :
    (neckArgument (p, j, x)).2 ∈ domain (neckReadout q) O ↔
      (j, x) ∈ domain (fun a : X × E ↦ q (p.1, a)) O := by
  change (Injective (vertical (neckReadout q) ((p.1, j.1), x)) ∧
      q (p.1, (j.1, x)) ∈ O) ↔
    (Injective (vertical (fun a : X × E ↦ q (p.1, a)) (j.1, x)) ∧
      q (p.1, (j.1, x)) ∈ O)
  rw [vertical_neckReadout q hq]

end JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients
