module

public import JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies
public import JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripClassCore

/-!
# Independence of the retained capped-window class from late physical cuts

The comparison uses only affine motion of the existing cut values inside
the already controlled end tails. The cap charts, original strip, complete
cap-centre paths and transverse endpoint sewing are held fixed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Pairwise.GraphTrace _root_.JainFirst.Pairwise Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))} {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (u : ContinuationStrip D lower upper input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- A concrete continuous motion of physical cuts gives equality for the
two prescribed actual smooth windows. All six map readbacks are literal;
no class equality or comparison homotopy is an input. -/
theorem actual_cut_path_class_eq
    (clock : ChordInterval → ℝ)
    (hclock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U)
    (endMinus endPlus : ℝ)
    (hMinusLabel : lower chordStart = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile endMinus) L)
    (hPlusLabel : lower chordFinish = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile endPlus) L)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (a b : C(ChordInterval,ℝ))
    (hconfMinus : ∀ τ t, t ∈ Width → stripMap u.map (a τ,t) ∈ ψminus.source ∧
      ‖ψminus (stripMap u.map (a τ,t))‖ < Gminus.radius)
    (hconfPlus : ∀ τ t, t ∈ Width → stripMap u.map (b τ,t) ∈ ψplus.source ∧
      ‖ψplus (stripMap u.map (b τ,t))‖ < Gplus.radius)
    (hclockMinus : ∀ τ, clock (stripParameter (a τ)) = endMinus)
    (hclockPlus : ∀ τ, clock (stripParameter (b τ)) = endPlus)
    (C₀ C₁ : SmoothCappedWindow I
      (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U))
    (hnStart : ∀ z, C₀.negative z = endpointSewnCap W endMinus
      (stripChartCap ψminus (stripMap u.map) (a 0)) z)
    (hwStart : ∀ z, C₀.window z = actualSewnWindow W clock u (a 0) (b 0) z)
    (hpStart : ∀ z, C₀.positive z = endpointSewnCap W endPlus
      (stripChartCap ψplus (stripMap u.map) (b 0)) z)
    (hnFinish : ∀ z, C₁.negative z = endpointSewnCap W endMinus
      (stripChartCap ψminus (stripMap u.map) (a 1)) z)
    (hwFinish : ∀ z, C₁.window z = actualSewnWindow W clock u (a 1) (b 1) z)
    (hpFinish : ∀ z, C₁.positive z = endpointSewnCap W endPlus
      (stripChartCap ψplus (stripMap u.map) (b 1)) z) :
    C₀.polygonClass = C₁.polygonClass := by
  let neg := sewnRadialCutFamily W u ψminus Gminus a hconfMinus endMinus
  let pos := sewnRadialCutFamily W u ψplus Gplus b hconfPlus endPlus
  let win := sewnWindowCutFamily W u clock hclock a b
  have hleft (τ t : ChordInterval) : neg (τ,(1,t)) = win (τ,(0,t)) := by
    rw [sewnRadialCutFamily_attaching]
    change _ = actualSewnWindow W clock u (a τ) (b τ) (0,t)
    rw [actualSewnWindow_left,hclockMinus]
  have hright (τ t : ChordInterval) : pos (τ,(1,t)) = win (τ,(1,t)) := by
    rw [sewnRadialCutFamily_attaching]
    change _ = actualSewnWindow W clock u (a τ) (b τ) (1,t)
    rw [actualSewnWindow_right,hclockPlus]
  have hrawMinus (τ : ChordInterval) : stripMap u.map (a τ,0) ∈ lower chordStart := by
    have hl : lower (stripParameter (a τ)) = lower chordStart := by
      rw [hLower,hMinusLabel,hclockMinus]
    simpa only [stripMap,chordParameter,projIcc_left,hl] using u.atLower (stripParameter (a τ))
  have hrawPlus (τ : ChordInterval) : stripMap u.map (b τ,0) ∈ lower chordFinish := by
    have hl : lower (stripParameter (b τ)) = lower chordFinish := by
      rw [hLower,hPlusLabel,hclockPlus]
    simpa only [stripMap,chordParameter,projIcc_left,hl] using u.atLower (stripParameter (b τ))
  have hrawUpperMinus (τ : ChordInterval) : stripMap u.map (a τ,1) ∈ upper chordStart := by
    simpa only [stripMap,chordParameter,projIcc_right,hUpper] using u.atUpper (stripParameter (a τ))
  have hrawUpperPlus (τ : ChordInterval) : stripMap u.map (b τ,1) ∈ upper chordFinish := by
    simpa only [stripMap,chordParameter,projIcc_right,hUpper] using u.atUpper (stripParameter (b τ))
  refine SmoothCappedWindow.class_eq_of_continuous_pieces C₀ C₁ neg win pos hleft hright
    (sewnRadialCutFamily_lower W u ψminus Gminus a hconfMinus endMinus L hMinusLabel hrawMinus)
    (fun τ s ↦ ?_) (fun τ s ↦ ?_) (fun τ s ↦ ?_)
    (sewnRadialCutFamily_lower W u ψplus Gplus b hconfPlus endPlus L hPlusLabel hrawPlus)
    (fun τ s ↦ ?_)
    (sewnCentrePath W endMinus (output chordStart))
    (sewnCentrePath W endPlus (input chordStart))
    (sewnRadialCutFamily_centre W u ψminus Gminus a hconfMinus endMinus)
    (sewnRadialCutFamily_centre W u ψplus Gplus b hconfPlus endPlus)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [hUpper,stripLabels] using
      sewnRadialCutFamily_upper W u ψminus Gminus a hconfMinus endMinus hrawUpperMinus τ s
  · exact actualSewnWindow_lower_mem W clock u L hLower (a τ) (b τ) s
  · change actualSewnWindow W clock u (a τ) (b τ) ((s : ℝ),1) ∈ U
    simpa only [hUpper] using actualSewnWindow_upper_mem W clock u (a τ) (b τ) s
  · simpa only [hUpper,stripLabels] using
      sewnRadialCutFamily_upper W u ψplus Gplus b hconfPlus endPlus hrawUpperPlus τ s
  · exact ContinuousMap.ext fun q ↦ (hnStart (q.1,q.2)).symm
  · exact ContinuousMap.ext fun q ↦ (hwStart (q.1,q.2)).symm
  · exact ContinuousMap.ext fun q ↦ (hpStart (q.1,q.2)).symm
  · exact ContinuousMap.ext fun q ↦ (hnFinish (q.1,q.2)).symm
  · exact ContinuousMap.ext fun q ↦ (hwFinish (q.1,q.2)).symm
  · exact ContinuousMap.ext fun q ↦ (hpFinish (q.1,q.2)).symm

end JainFirst.Unconditional.ContinuationCollaredClass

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

/-- Every sufficiently late pair of the already retained one-way capped
windows has the same integral relative class. The cap records, charts,
full sewn paths and selected physical cut sequences remain unchanged. -/
theorem FullProductEndpointCaps.eventually_cappedWindow_class_eq
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (caps.cappedWindow W hLower hUpper hSewn j).polygonClass =
        (caps.cappedWindow W hLower hUpper hSewn k).polygonClass := by
  obtain ⟨N,hN⟩ := exists_late_interpolated_cuts_in_retained_charts
    u Gminus Gplus hendMinus hendPlus caps.negativeCut caps.positiveCut
    caps.negative_tendsto caps.positive_tendsto
  refine ⟨N,fun j hj k hk ↦ ?_⟩
  let a := affineCutPath (caps.negativeCut j) (caps.negativeCut k)
  let b := affineCutPath (caps.positiveCut j) (caps.positiveCut k)
  have hm (τ : ChordInterval) : movingBoundaryClock forward (stripParameter (a τ)) =
      movingBoundaryClock forward chordStart := by
    change movingBoundaryClock forward
      (stripParameter ((1 - (τ : ℝ)) * caps.negativeCut j + (τ : ℝ) * caps.negativeCut k)) = _
    rw [movingBoundaryClock_nonpos forward
      (interpolated_cut_le (caps.cuts j).1 (caps.cuts k).1 τ.property),
      movingBoundaryClock_chordStart]
  have hp (τ : ChordInterval) : movingBoundaryClock forward (stripParameter (b τ)) =
      movingBoundaryClock forward chordFinish := by
    change movingBoundaryClock forward
      (stripParameter ((1 - (τ : ℝ)) * caps.positiveCut j + (τ : ℝ) * caps.positiveCut k)) = _
    rw [movingBoundaryClock_one_le forward
      (le_interpolated_cut (caps.cuts j).2.1 (caps.cuts k).2.1 τ.property),
      movingBoundaryClock_chordFinish]
  apply actual_cut_path_class_eq W u L U (movingBoundaryClock forward)
    (contDiff_movingBoundaryClock_stripParameter forward) hLower hUpper
    (movingBoundaryClock forward chordStart) (movingBoundaryClock forward chordFinish)
    (hLower chordStart) (hLower chordFinish) Gminus Gplus a b
    (fun τ t ht ↦ (hN j hj k hk τ τ.property t ht).1)
    (fun τ t ht ↦ (hN j hj k hk τ τ.property t ht).2) hm hp
    (caps.cappedWindow W hLower hUpper hSewn j)
    (caps.cappedWindow W hLower hUpper hSewn k)
  all_goals intro z
  all_goals simp only [a,b,affineCutPath_zero,affineCutPath_one]
  all_goals rfl

variable {clock : ChordInterval → ℝ} {cutMinus cutPlus : ℝ}

/-- The same cut-independence statement holds for the relative family,
including arbitrary original neck lengths and coinciding end clocks. -/
theorem SameEndFullProductEndpointCaps.eventually_cappedWindow_class_eq
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W)
    (hMinusLabel : lower chordStart = cobordismFixedBoundaryLower
      (movingProfile W forward chordStart) L)
    (hPlusLabel : lower chordFinish = cobordismFixedBoundaryLower
      (movingProfile W forward chordStart) L)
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
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn j).polygonClass =
        (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).polygonClass := by
  obtain ⟨N,hN⟩ := exists_late_interpolated_cuts_in_retained_charts
    u Gminus Gplus hendMinus hendPlus caps.negativeCut caps.positiveCut
    caps.negative_tendsto caps.positive_tendsto
  refine ⟨N,fun j hj k hk ↦ ?_⟩
  let a := affineCutPath (caps.negativeCut j) (caps.negativeCut k)
  let b := affineCutPath (caps.positiveCut j) (caps.positiveCut k)
  have hm (τ : ChordInterval) : clock (stripParameter (a τ)) =
      movingBoundaryClock forward chordStart :=
    hNegativeClock _ (interpolated_cut_le (caps.cuts j).1 (caps.cuts k).1 τ.property)
  have hp (τ : ChordInterval) : clock (stripParameter (b τ)) =
      movingBoundaryClock forward chordStart :=
    hPositiveClock _ (le_interpolated_cut (caps.cuts j).2.1 (caps.cuts k).2.1 τ.property)
  apply actual_cut_path_class_eq W u L U clock hPhysicalClock hLower hUpper
    (movingBoundaryClock forward chordStart) (movingBoundaryClock forward chordStart)
    hMinusLabel hPlusLabel Gminus Gplus a b
    (fun τ t ht ↦ (hN j hj k hk τ τ.property t ht).1)
    (fun τ t ht ↦ (hN j hj k hk τ τ.property t ht).2) hm hp
    (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn j)
    (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k)
  all_goals intro z
  all_goals simp only [a,b,affineCutPath_zero,affineCutPath_one]
  all_goals rfl

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
