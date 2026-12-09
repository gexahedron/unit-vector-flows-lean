module

public import JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClocks
public import JainFirst.Unconditional.ContinuationBreakingFrames.Neck
public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Floer.StripBreakClassConservation

/-! The original negative continuation preglue has the sum of the two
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
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- Read the actual variable-track preglue in its original fixed
coefficient labels. The literal negative sewing class retains the full
original exterior chords and both original component maps. -/
theorem eventually_negativeMovingPreglue_signedClass_add
    (retr : SquareNeighborhoodRetracts M F Low L₁)
    (hClosed₀ : IsClosed Low) (hClosed₁ : IsClosed L₁)
    (hcol : NegativeExactCollar K lower (fun _ ↦ L₁) P L₀ L₁) :
    ∀ᶠ R : ℝ in atTop, ∀ g : NegativeBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low L₁) false true (negativeBreakingPreglue C w u R)
        (fun t ↦ hLower t (g.atLower t)) g.atUpper = (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
        (coefficientView hLower w).polygonClass := by
  obtain ⟨R₀,hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  have hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R :=
    (eventually_ge_atTop R₀).mono fun R hR ↦ hR₀.at_length R hR
  let B := (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap (coefficientView hLower w)
  obtain ⟨Kimg,hKimg,hImg⟩ :=
    ContinuationBreakingFrames.exists_negative_compactImage C w u hcol
  let Kall := Kimg ∪ Set.range B
  have hKall : IsCompact Kall := hKimg.union (isCompact_range B.continuous)
  obtain ⟨ε,hε,hH⟩ := retr.exists_pos_fixed_end_homotopy_on_compact
    hKall hClosed₀ hClosed₁
  filter_upwards [eventually_negativeMovingPreglue_close_literalSew C w u hEnd hLower hAt hε,
    hImg] with R hR hImage
  intro g
  obtain ⟨q,hq₀,hq₁,hq⟩ := hR
  let U := negativeBreakingPreglue C w u R
  let A := U.comp (squareLengthReparam q)
  have hA₀ (s : CI) : A (s,0) ∈ Low := hLower (q s) (g.atLower (q s))
  have hA₁ (s : CI) : A (s,1) ∈ L₁ := g.atUpper (q s)
  have hB₀ (s : CI) : B (s,0) ∈ Low :=
    (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_lower (coefficientView hLower w) s
  have hB₁ (s : CI) : B (s,1) ∈ L₁ :=
    (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_upper (coefficientView hLower w) s
  have hAImage : Set.range A ⊆ Kall := by
    rintro z ⟨p,rfl⟩
    exact Or.inl (hImage (q p.1,p.2))
  have hBImage : Set.range B ⊆ Kall := subset_union_right
  obtain ⟨HH,hL,hU,hFix⟩ := hH A B hAImage hBImage hA₀ hA₁ hB₀ hB₁
    ((ContinuousMap.dist_lt_iff hε).mp hq)
  have hOut (t : CI) : A (0,t) = output.val t := by
    change U (q 0,t) = _
    rw [hq₀]
    exact g.atOutput t
  have hIn (t : CI) : A (1,t) = input t := by
    change U (q 1,t) = _
    rw [hq₁]
    exact g.atInput t
  let Labels := stripLabels Low L₁
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true A B
    hA₀ hA₁ hB₀ hB₁ HH output.val input hL hU
    (fun τ t ↦ (hFix 0 (fun t ↦ (hOut t).trans ((coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_start (coefficientView hLower w) t).symm) τ t).trans (hOut t))
    (fun τ t ↦ (hFix 1 (fun t ↦ (hIn t).trans ((coefficientView (fun _ ↦ hEnd) u.toContinuation).sewMap_finish (coefficientView hLower w) t).symm) τ t).trans (hIn t))
  have hReparam := signedSquareClass_length_reparam Labels false true U
    (fun t ↦ hLower t (g.atLower t)) g.atUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true B hB₀ hB₁ =
      (coefficientView (fun _ ↦ hEnd) u.toContinuation).polygonClass +
        (coefficientView hLower w).polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact (coefficientView (fun _ ↦ hEnd) u.toContinuation).sewClass_eq_add (coefficientView hLower w)
  exact hReparam.symm.trans (hClass.trans hSewn)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_signedClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_signedClass_add
