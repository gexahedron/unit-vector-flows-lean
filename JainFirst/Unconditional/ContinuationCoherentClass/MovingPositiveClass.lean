module

public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClocks
public import JainFirst.Unconditional.ContinuationBreakingFrames.Neck
public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Floer.StripBreakClassConservation

/-! The original positive continuation preglue has the sum of the two
original coefficient classes, with its variable analytic lower track retained.
The existing same-chart compact-image theorem supplies one compact target set;
compact-controlled label retractions and the actual physical sewing clock
construct a homotopy relative to both complete chords. No class identity,
energy comparison, compact target, or replacement chart is assumed. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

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
  {K : ContinuationData form} {L₀ L₁ Low : Set M}
  {lower : CI → Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- Read the actual compact preglue in its unchanged fixed pair. This is
the literal positive sewing class, not a proof about corrected strips or
a compactification. -/
theorem eventually_positiveMovingPreglue_signedClass_add
    (retr : SquareNeighborhoodRetracts M F Low L₁)
    (hClosed₀ : IsClosed Low) (hClosed₁ : IsClosed L₁)
    (hcol : PositiveExactCollar K lower (fun _ ↦ L₁) P L₀ L₁) :
    ∀ᶠ R : ℝ in atTop, ∀ g : PositiveBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low L₁) false true (positiveBreakingPreglue C w u R)
        (fun t ↦ hLower t (g.atLower t)) g.atUpper = (coefficientView hLower w).polygonClass +
        (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass := by
  obtain ⟨R₀,hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  have hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R :=
    (eventually_ge_atTop R₀).mono fun R hR ↦ hR₀.at_length R hR
  let B := (coefficientView hLower w).sewMap (coefficientView (fun _ ↦ hEnd) u.toContinuation)
  obtain ⟨Kimg,hKimg,hImg⟩ :=
    ContinuationBreakingFrames.exists_positive_compactImage C w u hcol
  let Kall := Kimg ∪ Set.range B
  have hKall : IsCompact Kall := hKimg.union (isCompact_range B.continuous)
  obtain ⟨ε,hε,hH⟩ := retr.exists_pos_fixed_end_homotopy_on_compact
    hKall hClosed₀ hClosed₁
  filter_upwards [eventually_positiveMovingPreglue_close_literalSew C w u hEnd hLower hAt hε,
    hImg] with R hR hImage
  intro g
  obtain ⟨q,hq₀,hq₁,hq⟩ := hR
  let U := positiveBreakingPreglue C w u R
  let A := U.comp (squareLengthReparam q)
  have hA₀ (s : CI) : A (s,0) ∈ Low := hLower (q s) (g.atLower (q s))
  have hA₁ (s : CI) : A (s,1) ∈ L₁ := g.atUpper (q s)
  have hB₀ (s : CI) : B (s,0) ∈ Low :=
    (coefficientView hLower w).sewMap_lower (coefficientView (fun _ ↦ hEnd) u.toContinuation) s
  have hB₁ (s : CI) : B (s,1) ∈ L₁ :=
    (coefficientView hLower w).sewMap_upper (coefficientView (fun _ ↦ hEnd) u.toContinuation) s
  have hAImage : Set.range A ⊆ Kall := by
    rintro z ⟨p,rfl⟩
    exact Or.inl (hImage (q p.1,p.2))
  have hBImage : Set.range B ⊆ Kall := subset_union_right
  obtain ⟨HH,hL,hU,hFix⟩ := hH A B hAImage hBImage hA₀ hA₁ hB₀ hB₁
    ((ContinuousMap.dist_lt_iff hε).mp hq)
  have hOut (t : CI) : A (0,t) = output t := by
    change U (q 0,t) = _
    rw [hq₀]
    exact g.atOutput t
  have hIn (t : CI) : A (1,t) = input.val t := by
    change U (q 1,t) = _
    rw [hq₁]
    exact g.atInput t
  let Labels := stripLabels Low L₁
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true A B
    hA₀ hA₁ hB₀ hB₁ HH output input.val hL hU
    (fun τ t ↦ (hFix 0 (fun t ↦ (hOut t).trans ((coefficientView hLower w).sewMap_start (coefficientView (fun _ ↦ hEnd) u.toContinuation) t).symm) τ t).trans (hOut t))
    (fun τ t ↦ (hFix 1 (fun t ↦ (hIn t).trans ((coefficientView hLower w).sewMap_finish (coefficientView (fun _ ↦ hEnd) u.toContinuation) t).symm) τ t).trans (hIn t))
  have hReparam := signedSquareClass_length_reparam Labels false true U
    (fun t ↦ hLower t (g.atLower t)) g.atUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true B hB₀ hB₁ =
      (coefficientView hLower w).polygonClass +
        (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact (coefficientView hLower w).sewClass_eq_add (coefficientView (fun _ ↦ hEnd) u.toContinuation)
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_signedClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_signedClass_add
