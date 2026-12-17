module

public import JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification

/-!
# The original class difference for two relative continuation strips

The interior data, clocks, physical cut sequences and their plateau
thresholds may all differ. The two cap records and one original chart pair
are retained. Equality of the endpoint clocks transports the chart labels
and identifies the full sewn endpoint paths, including their planar bands.
Consequently their explicit end corrections cancel in the class difference.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {forward : Bool}
  {K K' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper lower' upper' : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {v : ContinuationStrip K' lower' upper' input output}
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}
  {clock clock' : ChordInterval → ℝ}
  {cutMinus cutPlus cutMinus' cutPlus' : ℝ}

/-- At independent late cuts, the difference of the two literal retained
relative cap records equals the difference of their original unflattened
collars. One original chart geometry pair is transported along the exact
endpoint label equalities; no second chart or cap is selected. -/
theorem SameEndFullProductEndpointCaps.eventually_class_difference_eq_original_of_endClocks
    (capsU : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (capsV : SameEndFullProductEndpointCaps W forward v L U ψminus ψplus
      (fun r ↦ clock' (stripParameter r)) cutMinus' cutPlus')
    (hclock : Continuous clock) (hclock' : Continuous clock')
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hPhysicalClock' : ContDiff ℝ ∞ (fun r : ℝ ↦ clock' (stripParameter r)))
    (hStartU : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinishU : clock chordFinish = movingBoundaryClock forward chordStart)
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U)
    (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) L)
    (hUpper' : ∀ c, upper' c = U)
    (hSewnU : capsU.SewnReadbacks W) (hSewnV : capsV.SewnReadbacks W)
    (hNegativeClock : ∀ r ≤ cutMinus,
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock : ∀ r, cutPlus ≤ r →
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hNegativeClock' : ∀ r ≤ cutMinus',
      clock' (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock' : ∀ r, cutPlus' ≤ r →
      clock' (stripParameter r) = movingBoundaryClock forward chordStart)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
          (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass =
        actualCollaredClass W hclock u L U hLower hUpper -
          actualCollaredClass W hclock' v L U hLower' hUpper' := by
  have hStartV : clock' chordStart = movingBoundaryClock forward chordStart :=
    hStart.symm.trans hStartU
  have hFinishV : clock' chordFinish = movingBoundaryClock forward chordStart :=
    hFinish.symm.trans hFinishU
  have hMinusLabel : lower chordStart = lower' chordStart := by
    rw [hLower,hLower',hStart]
  have hPlusLabel : lower chordFinish = lower' chordFinish := by
    rw [hLower,hLower',hFinish]
  have hUpperMinus : upper chordStart = upper' chordStart := by
    rw [hUpper,hUpper']
  have hUpperPlus : upper chordFinish = upper' chordFinish := by
    rw [hUpper,hUpper']
  let Gminus' := Gminus.relabel hMinusLabel hUpperMinus
  let Gplus' := Gplus.relabel hPlusLabel hUpperPlus
  obtain ⟨Nu,hu⟩ := capsU.eventually_cappedWindow_class_eq_whole W hclock hPhysicalClock
    hStartU hFinishU hLower hUpper hSewnU hNegativeClock hPositiveClock
    Gminus Gplus hendMinus hendPlus
  obtain ⟨Nv,hv⟩ := capsV.eventually_cappedWindow_class_eq_whole W hclock' hPhysicalClock'
    hStartV hFinishV hLower' hUpper' hSewnV hNegativeClock' hPositiveClock'
    Gminus' Gplus' hendMinus hendPlus
  refine ⟨max Nu Nv,fun j hj k hk ↦ ?_⟩
  rw [hu j ((le_max_left Nu Nv).trans hj),hv k ((le_max_right Nu Nv).trans hk)]
  exact actualSewnWholeClass_sub_eq_original_of_endClocks W hclock u L U hLower hUpper
    hclock' v hLower' hUpper' hStart hFinish

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
