module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalFrontierParentReadback
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundedNativeStripGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalFrontierParentReadback

/-! Local exterior comparison in an unchanged original parent chart.
Every exposed support is accounted for; unrelated supports eventually
miss each bounded native parent test. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "CI" => ChordInterval
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

variable {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- Global comparison outside all exposed physical cuts implies the
needed local comparison outside direct-child cuts on every bounded
native parent test. Actual shape data includes stored attachment points;
the original nearest forest and slow distant widths exclude all other
frontier supports. No equation is imposed on the modified square. -/
theorem original_parent_bounded_exterior_after_frontier_changes
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hNearest : NativeForestNearestRows T.forest) (parent : Fin N)
    (shape : NativePhysicalChartShape (P.center parent) (P.scale parent) (P.domain parent))
    (hScale : Tendsto (P.scale parent) atTop (𝓝 0))
    (frontier : Set (Fin N))
    (hFrontier : ∀ j ∈ frontier,
      (∃ q,T.forest.parent j = some (parent,q)) ∨
      (j ≠ parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : Fin N → ℕ → ℝ)
    (hDistantWidth : ∀ j ∈ frontier,j ≠ parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      Tendsto (fun n ↦ R j n*
        max |P.scale j (σ n)| |P.scale parent (σ n)|/
          dist (P.center j (σ n)) (P.center parent (σ n))) atTop (𝓝 0))
    (cut : Fin N → ℕ → Set ℂ)
    (hSupport : ∀ᶠ n in atTop,∀ j ∈ frontier,∀ z ∈ cut j n,
      dist z (P.center j (σ n)) ≤ R j n*|P.scale j (σ n)|)
    (ε : ℕ → ℝ) (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
      (∀ j ∈ frontier,z ∉ cut j n) →
        dist (signedStripPhysicalMap (w n) (L z))
          (stripMap (u (P.subsequence (σ n))).map (L z)) ≤ ε n)
    {A : Set ℂ} (hA : Bornology.IsBounded A) (hAS : A ⊆ P.domain parent) :
    ∀ᶠ n in atTop,∀ z ∈ A,
      (∀ j ∈ frontier,T.forest.IsParent parent j →
        aff (P.center parent (σ n)) (P.scale parent (σ n)) z ∉ cut j n) →
      dist (signedStripPhysicalMap (w n)
        (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)))
        (stripMap (u (P.subsequence (σ n))).map
          (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z))) ≤ ε n := by
  classical
  have hr : ∀ᶠ n in atTop,P.scale parent (σ n) ≠ 0 :=
    hσ.tendsto_atTop.eventually (P.scale_nonzero parent)
  have hInside :=
    (shape.refine hσ).eventually_affine_bounded_domain_mem_strip hr
      (hScale.comp hσ.tendsto_atTop) hA hAS
  have hAvoid : ∀ᶠ n in atTop,∀ j ∈ frontier,
      ¬ T.forest.IsParent parent j → ∀ z ∈ A,
      R j n*|P.scale j (σ n)| <
        dist (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)
          (P.center j (σ n)) := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : j ∈ frontier
    · rcases hFrontier j hj with hChild | ⟨hNe,hNoJP,hNoPJ⟩
      · exact Eventually.of_forall fun _ _ hNot ↦ (hNot hChild).elim
      · have hApart := (hNearest.path_incomparable_pair_distant hNe hNoJP hNoPJ).comp
          hσ.tendsto_atTop
        have hApart' : Tendsto
            (fun n ↦ dist (P.center parent (σ n)) (P.center j (σ n))/
              max |P.scale parent (σ n)| |P.scale j (σ n)|) atTop atTop := by
          simpa only [Function.comp_def,dist_comm,max_comm] using hApart
        have hWidth' : Tendsto
            (fun n ↦ R j n*max |P.scale parent (σ n)| |P.scale j (σ n)|/
              dist (P.center parent (σ n)) (P.center j (σ n))) atTop (𝓝 0) := by
          simpa only [dist_comm,max_comm] using
            hDistantWidth j hj hNe hNoJP hNoPJ
        exact (distant_growing_support_avoids_fixed_affine_test
          hA hr hApart' hWidth').mono fun _ hn _ _ ↦ hn
    · exact Eventually.of_forall fun _ hFalse ↦ (hj hFalse).elim
  filter_upwards [hInside,hAvoid,hSupport,hOutside]
    with n hIn hAvoidn hSupp hOut z hz hChildren
  apply hOut _ (hIn z hz)
  intro j hj hCut
  by_cases hChild : T.forest.IsParent parent j
  · exact hChildren j hj hChild hCut
  · exact (not_le.mpr (hAvoidn j hj hChild z hz)) (hSupp j hj _ hCut)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_parent_bounded_exterior_after_frontier_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_parent_bounded_exterior_after_frontier_changes
