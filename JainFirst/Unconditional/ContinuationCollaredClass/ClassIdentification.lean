module

public import JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence
public import JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison

/-!
# Identify the original capped relative continuation class

Every sufficiently late retained capped window is compared with the same
whole sewn collar. The explicit two end-path correction chains then recover
the original unflattened collar class. Neither correction is discarded.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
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

variable {forward : Bool} {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- The SAME one-way cap record eventually represents the whole original
collar with its fixed cap sewing. The threshold may depend on the solution. -/
theorem FullProductEndpointCaps.eventually_cappedWindow_class_eq_whole
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ k ≥ N,
      (caps.cappedWindow W hLower hUpper hSewn k).polygonClass =
        actualSewnWholeClass W (continuous_movingBoundaryClock forward) u L U hLower hUpper := by
  obtain ⟨A,hA⟩ := exists_output_tail_in_retained_chart u Gminus hendMinus
  obtain ⟨B,hB⟩ := exists_input_tail_in_retained_chart u Gplus hendPlus
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((caps.negative_tendsto.eventually (eventually_le_atBot A)).and
      (caps.positive_tendsto.eventually (eventually_ge_atTop B)))
  refine ⟨N,fun k hk ↦ ?_⟩
  have hm : ∀ c ≤ stripParameter (caps.negativeCut k),
      movingBoundaryClock forward c = movingBoundaryClock forward chordStart := by
    apply compact_negative_clock_plateau rfl
    intro r hr
    rw [movingBoundaryClock_nonpos forward (hr.trans (caps.cuts k).1),
      movingBoundaryClock_chordStart]
  have hp : ∀ c, stripParameter (caps.positiveCut k) ≤ c →
      movingBoundaryClock forward c = movingBoundaryClock forward chordFinish := by
    apply compact_positive_clock_plateau rfl
    intro r hr
    rw [movingBoundaryClock_one_le forward ((caps.cuts k).2.1.trans hr),
      movingBoundaryClock_chordFinish]
  exact actual_cappedWindow_class_eq_whole W (continuous_movingBoundaryClock forward)
    u L U hLower hUpper Gminus Gplus hendMinus hendPlus
    (caps.negativeCut k) (caps.positiveCut k)
    (fun r hr t ht ↦ hA r (hr.trans (hN k hk).1) t ht)
    (fun r hr t ht ↦ hB r ((hN k hk).2.trans hr) t ht) hm hp
    (caps.cappedWindow W hLower hUpper hSewn k)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Exact identification with the original unflattened collar, including
the signed corrections of its two complete original endpoint paths. -/
theorem FullProductEndpointCaps.eventually_cappedWindow_class_identification
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ k ≥ N,
      (caps.cappedWindow W hLower hUpper hSewn k).polygonClass =
        actualCollaredClass W (continuous_movingBoundaryClock forward) u L U hLower hUpper +
          actualCollarEndCorrection W (continuous_movingBoundaryClock forward)
            u L U hLower hUpper 1 -
          actualCollarEndCorrection W (continuous_movingBoundaryClock forward)
            u L U hLower hUpper 0 := by
  obtain ⟨N,hN⟩ := caps.eventually_cappedWindow_class_eq_whole W hLower hUpper hSewn
    Gminus Gplus hendMinus hendPlus
  exact ⟨N,fun k hk ↦ (hN k hk).trans
    (actualSewnWholeClass_eq_original_add_endCorrections W
      (continuous_movingBoundaryClock forward) u L U hLower hUpper)⟩

variable {clock : ChordInterval → ℝ} {cutMinus cutPlus : ℝ}

/-- Same-end relative caps represent the same original whole collar at
every sufficiently late retained cut. The two independent parameters and
the original nonnegative neck remain external fixed data. -/
theorem SameEndFullProductEndpointCaps.eventually_cappedWindow_class_eq_whole
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hclock : Continuous clock)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hStart : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinish : clock chordFinish = movingBoundaryClock forward chordStart)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (hNegativeClock : ∀ r ≤ cutMinus,
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock : ∀ r, cutPlus ≤ r →
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ k ≥ N,
      (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).polygonClass =
        actualSewnWholeClass W hclock u L U hLower hUpper := by
  obtain ⟨A,hA⟩ := exists_output_tail_in_retained_chart u Gminus hendMinus
  obtain ⟨B,hB⟩ := exists_input_tail_in_retained_chart u Gplus hendPlus
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((caps.negative_tendsto.eventually (eventually_le_atBot A)).and
      (caps.positive_tendsto.eventually (eventually_ge_atTop B)))
  refine ⟨N,fun k hk ↦ ?_⟩
  have hm : ∀ c ≤ stripParameter (caps.negativeCut k), clock c = clock chordStart :=
    compact_negative_clock_plateau rfl (fun r hr ↦
      (hNegativeClock r (hr.trans (caps.cuts k).1)).trans hStart.symm)
  have hp : ∀ c, stripParameter (caps.positiveCut k) ≤ c → clock c = clock chordFinish :=
    compact_positive_clock_plateau rfl (fun r hr ↦
      (hPositiveClock r ((caps.cuts k).2.1.trans hr)).trans hFinish.symm)
  apply actual_cappedWindow_class_eq_whole W hclock u L U hLower hUpper
    Gminus Gplus hendMinus hendPlus (caps.negativeCut k) (caps.positiveCut k)
    (fun r hr t ht ↦ hA r (hr.trans (hN k hk).1) t ht)
    (fun r hr t ht ↦ hB r ((hN k hk).2.trans hr) t ht) hm hp
    (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k)
  · intro z
    change endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)) z =
        endpointSewnCap W (clock chordStart)
          (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)) z
    rw [hStart]
  · intro z
    rfl
  · intro z
    change endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)) z =
        endpointSewnCap W (clock chordFinish)
          (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)) z
    rw [hFinish]

/-- The full original relative collar class is recovered with the exact
ordered end corrections, for the same retained relative cap record. -/
theorem SameEndFullProductEndpointCaps.eventually_cappedWindow_class_identification
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hclock : Continuous clock)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hStart : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinish : clock chordFinish = movingBoundaryClock forward chordStart)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (hNegativeClock : ∀ r ≤ cutMinus,
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock : ∀ r, cutPlus ≤ r →
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ k ≥ N,
      (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).polygonClass =
        actualCollaredClass W hclock u L U hLower hUpper +
          actualCollarEndCorrection W hclock u L U hLower hUpper 1 -
          actualCollarEndCorrection W hclock u L U hLower hUpper 0 := by
  obtain ⟨N,hN⟩ := caps.eventually_cappedWindow_class_eq_whole W hclock hPhysicalClock
    hStart hFinish hLower hUpper hSewn hNegativeClock hPositiveClock
    Gminus Gplus hendMinus hendPlus
  exact ⟨N,fun k hk ↦ (hN k hk).trans
    (actualSewnWholeClass_eq_original_add_endCorrections W hclock u L U hLower hUpper)⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
