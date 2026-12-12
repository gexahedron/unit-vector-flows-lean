module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Transition
public import JainFirst.Unconditional.MovingTransitionIntegral.Graph
public import JainFirst.Pairwise.NativeContinuationEndpointActualArea
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Pairwise.NativeContinuationEndpointActualArea
import all JainFirst.Unconditional.MovingTransitionIntegral.Graph

/-! The boundary primitive is a function of one clock and one full path. The endpoint Hamiltonian vanishes for each selected cylindrical end, including clock one. -/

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

def endPrimitive (q : Key) : ℝ :=
  0 - q.1 * PlanarGraphContinuation.primitive H J (π (q.2 (chordParameter 0))).1

def bandTerm (d : Bool) (v : ContinuationStrip K lower upper input output) : ℝ :=
  transition π H J (single d) v

theorem area_and_boundary (v : ContinuationStrip K lower upper input output)
    {t : ChordInterval → ℝ} {l r T : ℝ}
    (ht : ContDiff ℝ ∞ (fun q ↦ t (stripParameter q)))
    (hw : ClockEnds (fun q ↦ t (stripParameter q)) T l r)
    {D : ℝ → M → ℝ} (he : K.CylindricalEnds T D D)
    (hd : Continuous (uncurry D)) (hz : ∀ s x, D s x = 0)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    {capped : ℕ → ℝ} {A : ℝ} (hA : Tendsto capped atTop (𝓝 A))
    (hC : Tendsto (fun n ↦ capped n - actualStripAndCollarArea W t v (a n) (b n))
      atTop (𝓝 0)) :
    v.energy = A + endPrimitive W (r, fun z ↦ input z) -
      endPrimitive W (l, fun z ↦ output z) +
      transition π H J (fun q ↦ t (stripParameter q)) v := by
  have h₀ : ContDiff ℝ ∞ H := contDiff_cylindricalTestProfile W.H (W.C+1)
  have h₁ : ContDiff ℝ ∞ J := contDiff_cylindricalTestProfile W.H (-W.C-2)
  have hω : (σ).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic ι)).isNondegenerate
  have hh (p : C(ChordInterval,M)) : continuationEndIntegral D p = 0 := by
    simp [continuationEndIntegral,hz]
  have h := area_of_cap_cuts π (h₀.of_le (by simp)) (h₁.of_le (by simp))
    (ht.of_le (by simp)) hw he hω hd hd v ha hb hA (by
      simp only [actualStripAndCollarArea,fullArea_eq_planar (sphereProductForm ι) h₀ h₁ ht
        (contMDiff_nativeLowerBoundary v)] at hC
      exact hC)
  simp only [endpoint,hh] at h
  exact h

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
