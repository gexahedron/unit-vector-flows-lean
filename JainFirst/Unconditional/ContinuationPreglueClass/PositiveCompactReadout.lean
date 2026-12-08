module

public import JainFirst.Unconditional.ContinuationPreglueClass.PositiveCompactClocks
public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Floer.StripBreakClassConservation

/-! The literal positive fixed-compact preglue has the same signed class
as the literal continuation–autonomous sewing. The verified physical clock
and the fixed original labels give this equality before solving a corrected
equation or proving energy convergence. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ : Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)

/-- Read the actual compact preglue in its unchanged fixed pair. This is
the literal positive sewing class, not a proof about corrected strips or
a compactification. -/
theorem eventually_positivePreglue_signedClass_add
    [CompactSpace M] (retr : SquareNeighborhoodRetracts M F L₀ L₁)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R) :
    ∀ᶠ R : ℝ in atTop, ∀ g : PositiveBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels L₀ L₁) false true (positiveBreakingPreglue C w u R)
        g.atLower g.atUpper = w.polygonClass + u.toContinuation.polygonClass := by
  obtain ⟨ε,hε,hH⟩ := retr.exists_pos_fixed_end_homotopy_on_compact
    (K := (Set.univ : Set M)) isCompact_univ hClosed₀ hClosed₁
  filter_upwards [eventually_positivePreglue_close_literalSew C w u hAt hε]
    with R hR
  intro g
  obtain ⟨q,hq₀,hq₁,hq⟩ := hR
  let U := positiveBreakingPreglue C w u R
  let A := U.comp (squareLengthReparam q)
  let B := w.sewMap u.toContinuation
  have hA₀ (s : CI) : A (s,0) ∈ L₀ := g.atLower (q s)
  have hA₁ (s : CI) : A (s,1) ∈ L₁ := g.atUpper (q s)
  have hB₀ (s : CI) : B (s,0) ∈ L₀ := w.sewMap_lower u.toContinuation s
  have hB₁ (s : CI) : B (s,1) ∈ L₁ := w.sewMap_upper u.toContinuation s
  obtain ⟨HH,hL,hU,hFix⟩ := hH A B (subset_univ _) (subset_univ _) hA₀ hA₁ hB₀ hB₁
    ((ContinuousMap.dist_lt_iff hε).mp hq)
  have hOut (t : CI) : A (0,t) = output t := by
    change U (q 0,t) = _
    rw [hq₀]
    exact g.atOutput t
  have hIn (t : CI) : A (1,t) = input.val t := by
    change U (q 1,t) = _
    rw [hq₁]
    exact g.atInput t
  let Labels := stripLabels L₀ L₁
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true A B
    hA₀ hA₁ hB₀ hB₁ HH output input.val hL hU
    (fun τ t ↦ (hFix 0 (fun t ↦ (hOut t).trans (w.sewMap_start u.toContinuation t).symm) τ t).trans (hOut t))
    (fun τ t ↦ (hFix 1 (fun t ↦ (hIn t).trans (w.sewMap_finish u.toContinuation t).symm) τ t).trans (hIn t))
  have hReparam := signedSquareClass_length_reparam Labels false true U
    g.atLower g.atUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true B hB₀ hB₁ =
      w.polygonClass + u.toContinuation.polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact w.sewClass_eq_add u.toContinuation
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Unconditional.ContinuationPreglueClass

/-- info: 'JainFirst.Unconditional.ContinuationPreglueClass.eventually_positivePreglue_signedClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationPreglueClass.eventually_positivePreglue_signedClass_add
