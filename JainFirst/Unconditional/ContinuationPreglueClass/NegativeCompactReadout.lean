module

public import JainFirst.Unconditional.ContinuationPreglueClass.NegativeCompactClocks
public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Floer.StripBreakClassConservation

/-! The literal negative fixed-compact preglue has the same signed class
as the literal autonomous–continuation sewing. The verified physical clock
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
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)

/-- Read the actual compact preglue in its unchanged fixed pair. This is
the literal negative sewing class, not a proof about corrected strips or
a compactification. -/
theorem eventually_negativePreglue_signedClass_add
    [CompactSpace M] (retr : SquareNeighborhoodRetracts M F L₀ L₁)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R) :
    ∀ᶠ R : ℝ in atTop, ∀ g : NegativeBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels L₀ L₁) false true (negativeBreakingPreglue C w u R)
        g.atLower g.atUpper = u.toContinuation.polygonClass + w.polygonClass := by
  obtain ⟨ε,hε,hH⟩ := retr.exists_pos_fixed_end_homotopy_on_compact
    (K := (Set.univ : Set M)) isCompact_univ hClosed₀ hClosed₁
  filter_upwards [eventually_negativePreglue_close_literalSew C w u hAt hε]
    with R hR
  intro g
  obtain ⟨q,hq₀,hq₁,hq⟩ := hR
  let U := negativeBreakingPreglue C w u R
  let A := U.comp (squareLengthReparam q)
  let B := u.toContinuation.sewMap w
  have hA₀ (s : CI) : A (s,0) ∈ L₀ := g.atLower (q s)
  have hA₁ (s : CI) : A (s,1) ∈ L₁ := g.atUpper (q s)
  have hB₀ (s : CI) : B (s,0) ∈ L₀ := u.toContinuation.sewMap_lower w s
  have hB₁ (s : CI) : B (s,1) ∈ L₁ := u.toContinuation.sewMap_upper w s
  obtain ⟨HH,hL,hU,hFix⟩ := hH A B (subset_univ _) (subset_univ _) hA₀ hA₁ hB₀ hB₁
    ((ContinuousMap.dist_lt_iff hε).mp hq)
  have hOut (t : CI) : A (0,t) = output.val t := by
    change U (q 0,t) = _
    rw [hq₀]
    exact g.atOutput t
  have hIn (t : CI) : A (1,t) = input t := by
    change U (q 1,t) = _
    rw [hq₁]
    exact g.atInput t
  let Labels := stripLabels L₀ L₁
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true A B
    hA₀ hA₁ hB₀ hB₁ HH output.val input hL hU
    (fun τ t ↦ (hFix 0 (fun t ↦ (hOut t).trans (u.toContinuation.sewMap_start w t).symm) τ t).trans (hOut t))
    (fun τ t ↦ (hFix 1 (fun t ↦ (hIn t).trans (u.toContinuation.sewMap_finish w t).symm) τ t).trans (hIn t))
  have hReparam := signedSquareClass_length_reparam Labels false true U
    g.atLower g.atUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true B hB₀ hB₁ =
      u.toContinuation.polygonClass + w.polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact u.toContinuation.sewClass_eq_add w
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Unconditional.ContinuationPreglueClass

/-- info: 'JainFirst.Unconditional.ContinuationPreglueClass.eventually_negativePreglue_signedClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationPreglueClass.eventually_negativePreglue_signedClass_add
