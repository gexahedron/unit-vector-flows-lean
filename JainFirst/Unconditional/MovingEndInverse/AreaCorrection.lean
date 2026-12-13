module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Transition
public import JainFirst.Unconditional.MovingTransitionIntegral.Graph
public import JainFirst.Pairwise.NativeContinuationEndpointActualArea
public import JainFirst.Unconditional.FixedContinuationFiniteness.Band
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Pairwise.NativeContinuationEndpointActualArea
import all JainFirst.Unconditional.MovingTransitionIntegral.Graph

/-! The area correction on a single level in the original coordinates. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Floer JainFirst.Floer.FixedTransition JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.Pairwise GraphTrace NativeContinuationBoundaryCollar
  JainFirst.Unconditional.FixedContinuationFiniteness
  JainFirst.Unconditional.MovingTransitionIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 320000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι
local notation "H" => NativeCylindricalTestWindow.outgoingProfile W
local notation "J" => NativeCylindricalTestWindow.incomingProfile W
local notation "Key" => ℝ × (ChordInterval → M)
local notation "π" => tracePlane ι

variable {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}


theorem moving_leg_correction {A : StripData σ}
    (hA : ∀ t x, A.hamiltonian (t,x) = 0)
    {ρ : ℝ → ℝ} {l r : ℝ} (hl : Leg A K ρ l r)
    (u : ContinuationStrip K lower upper input output) :
    u.energy - collaredArea π H J ρ u =
      endPrimitive W (r, fun z ↦ input z) - endPrimitive W (l, fun z ↦ output z) +
        transition π H J ρ u := by
  have h₀ : ContDiff ℝ ∞ H := contDiff_cylindricalTestProfile W.H (W.C+1)
  have h₁ : ContDiff ℝ ∞ J := contDiff_cylindricalTestProfile W.H (-W.C-2)
  have hω : (σ).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic ι)).isNondegenerate
  have hh (p : C(ChordInterval,M)) : continuationEndIntegral (endFn A) p = 0 := by
    simp [continuationEndIntegral,endFn,hA]
  have hc := hl.correction hω π (h₀.of_le (by simp)) (h₁.of_le (by simp)) u
  simp only [endpoint,hh] at hc
  exact hc

theorem moving_flat_correction {A : StripData σ}
    (hA : ∀ t x, A.hamiltonian (t,x) = 0)
    {ρ : ℝ → ℝ} {r : ℝ} (hl : Flat A K ρ r r)
    (u : ContinuationStrip K lower upper input output) :
    u.energy - collaredArea π H J ρ u =
      endPrimitive W (r, fun z ↦ input z) - endPrimitive W (r, fun z ↦ output z) := by
  have ht : transition π H J ρ u = 0 := hl.zero π H J (stripMap u.map)
  rw [moving_leg_correction W hA hl.leg u,ht,add_zero]
end JainFirst.Pairwise.NativeCylindricalSelectedComparison
