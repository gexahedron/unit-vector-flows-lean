module

public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseAppend
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# One strict diagonal for actual child radii and vanishing seam errors

For every requested accuracy the continuous cutting construction supplies
fixed radii and an eventual certificate. A single strict selection keeps
each such certificate and makes all finitely many physical child widths
vanish relative to their actual parent scales. The same original forest,
payloads, attachment coordinates and rescaled maps are retained.

The final theorem applies the vanishing-error parent-readback consumer
on that selection. It does not assert convergence at a parent attachment
or construct a whole-tree class identity.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Countable eventual choice can satisfy an arbitrary chosen certificate
while slowing every prescribed radius against each finite vanishing
scale. The radii themselves need not be bounded or monotone. -/
theorem exists_strict_refinement_vanishing_weighted_scales
    {J : Type} [Finite J] (R : J → ℕ → ℝ) (a : J → ℕ → ℝ)
    (ha : ∀ j, Tendsto (a j) atTop (𝓝 0))
    (certificate : ℕ → ℕ → Prop)
    (hcertificate : ∀ k, ∀ᶠ n in atTop, certificate k n) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ k, certificate k (τ k)) ∧
      ∀ j, Tendsto (fun k ↦ R j k * a j (τ k)) atTop (𝓝 0) := by
  have hsmall (k : ℕ) :
      ∀ᶠ n in atTop, ∀ j, |R j k * a j n| < 1 / ((k : ℝ) + 1) := by
    apply Filter.eventually_all.2
    intro j
    have h : Tendsto (fun n ↦ R j k * a j n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (ha j).const_mul (R j k)
    simpa only [Real.dist_eq, sub_zero] using
      Metric.tendsto_nhds.1 h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨τ, hτ, hchosen⟩ := extraction_forall_of_eventually
    (fun k ↦ (hcertificate k).and (hsmall k))
  refine ⟨τ, hτ, fun k ↦ (hchosen k).1, ?_⟩
  intro j
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [he.eventually (Iio_mem_nhds hε)] with k hk
  rw [Real.dist_eq, sub_zero]
  exact ((hchosen k).2 j).trans hk

local notation "CI" => ChordInterval
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

variable {E H M ι J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Finite J]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {input output : C(CI, M)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- The existing original packing refinement retains the entire matched
forest. Only its sequence indices, centres and scales are composed. -/
private def refineOriginalForest
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    OriginalRescaledMatchedBubbleTrees (P.refineOriginal τ hτ) roots where
  forest := {
    root := T.forest.root
    bubble := T.forest.bubble
    domain_exact := T.forest.domain_exact
    curve_exact := T.forest.curve_exact
    parent := T.forest.parent
    parent_site := by
      intro i j z h
      obtain ⟨hz, hdom, hroot, hcenter, hscale⟩ := T.forest.parent_site h
      exact ⟨hz, hdom, hroot, hcenter.comp hτ.tendsto_atTop, hscale.refine hτ⟩
    parent_match := T.forest.parent_match
    root_match := T.forest.root_match
  }
  maps i := (T.maps i).refine hτ
  every_root := T.every_root

/-- All actual edges, possibly with different parents, use one strict
selection. The only scale premise is already a field of the matched
original forest. Every requested eventual certificate is retained. -/
theorem original_forest_exists_strict_cut_diagonal
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (parent child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent j, q j))
    (R : J → ℕ → ℝ) (certificate : ℕ → ℕ → Prop)
    (hcertificate : ∀ k, ∀ᶠ n in atTop, certificate k n) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ k, certificate k (τ k)) ∧
      ∀ j, Tendsto
        (fun k ↦ (R j k * |P.scale (child j) (τ k)|) / |P.scale (parent j) (τ k)|)
        atTop (𝓝 0) := by
  have hscale (j : J) :
      Tendsto (fun n ↦ |P.scale (child j) n| / |P.scale (parent j) n|)
        atTop (𝓝 0) := by
    have h := (T.forest.parent_site (hParent j)).2.2.2.2
    change Tendsto (fun n ↦ P.scale (child j) n / P.scale (parent j) n)
      atTop (𝓝 0) at h
    simpa only [abs_div, abs_zero] using h.abs
  obtain ⟨τ, hτ, hcert, hwidth⟩ :=
    exists_strict_refinement_vanishing_weighted_scales R _ hscale certificate hcertificate
  exact ⟨τ, hτ, hcert, fun j ↦ by
    simpa only [mul_div_assoc] using hwidth j⟩

/-- Cut certificates at accuracy 1/(k+1) and arbitrary fixed k-th child
radii admit one strict diagonal on which the same original parent map is
still the locally uniform limit away from its actual attachments.
The certificate may contain the class identities and every exact
boundary-path constraint supplied by the cutting construction. -/
theorem original_parent_patched_values_on_strict_cut_diagonal
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent, q j))
    (R : J → ℕ → ℝ)
    (w : ℕ → ℕ → C(CI × CI, M))
    (certificate : ℕ → ℕ → Prop)
    (hcertificate : ∀ k, ∀ᶠ n in atTop, certificate k n)
    (hOutside : ∀ k, ∀ᶠ n in atTop, ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j k * |P.scale (child j) n| < dist z (P.center (child j) n)) →
        dist (signedStripPhysicalMap (w k n) (L z))
          (stripMap (u (P.subsequence n)).map (L z)) ≤ 1 / ((k : ℝ) + 1)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ k, certificate k (τ k)) ∧
      (∀ j, Tendsto
        (fun k ↦ (R j k * |P.scale (child j) (τ k)|) / |P.scale parent (τ k)|)
        atTop (𝓝 0)) ∧
      TendstoLocallyUniformlyOn
        (fun k z ↦ signedStripPhysicalMap (w k (τ k))
          (L (aff (P.center parent (τ k)) (P.scale parent (τ k)) z)))
        (P.map parent) atTop (P.domain parent \ (P.attachment parent : Set ℂ)) := by
  let cutCertificate (k n : ℕ) : Prop :=
    certificate k n ∧ ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j k * |P.scale (child j) n| < dist z (P.center (child j) n)) →
        dist (signedStripPhysicalMap (w k n) (L z))
          (stripMap (u (P.subsequence n)).map (L z)) ≤ 1 / ((k : ℝ) + 1)
  have hcut : ∀ k, ∀ᶠ n in atTop, cutCertificate k n :=
    fun k ↦ (hcertificate k).and (hOutside k)
  obtain ⟨τ, hτ, hcert, hwidth⟩ :=
    original_forest_exists_strict_cut_diagonal T (fun _ ↦ parent) child q
      hParent R cutCertificate hcut
  refine ⟨τ, hτ, fun k ↦ (hcert k).1, hwidth, ?_⟩
  let T' := refineOriginalForest T τ hτ
  have hParent' : ∀ j, T'.forest.parent (child j) = some (parent, q j) := hParent
  have hwidth' (j : J) :
      Tendsto
        (fun n ↦ (R j n * |(P.refineOriginal τ hτ).scale (child j) n|) /
          |(P.refineOriginal τ hτ).scale parent n|) atTop (𝓝 0) := hwidth j
  have hOutside' : ∀ᶠ n in atTop, ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j n * |(P.refineOriginal τ hτ).scale (child j) n| <
        dist z ((P.refineOriginal τ hτ).center (child j) n)) →
        dist (signedStripPhysicalMap (w n (τ n)) (L z))
          (stripMap (u ((P.refineOriginal τ hτ).subsequence n)).map (L z)) ≤
            1 / ((n : ℝ) + 1) :=
    Eventually.of_forall fun n ↦ (hcert n).2
  exact original_packed_parent_approximate_values_away_from_attachments
    T' parent child q hParent' R hwidth'
    (fun n ↦ 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n ↦ w n (τ n)) hOutside'

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_strict_refinement_vanishing_weighted_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_strict_refinement_vanishing_weighted_scales

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_forest_exists_strict_cut_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_forest_exists_strict_cut_diagonal

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_parent_patched_values_on_strict_cut_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_parent_patched_values_on_strict_cut_diagonal
