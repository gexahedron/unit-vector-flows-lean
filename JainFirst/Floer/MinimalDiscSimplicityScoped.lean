module

public import JainFirst.Floer.MinimalDiscSimplicity
public import JainFirst.Floer.MinimalDiscSimplicityLocal
public import JainFirst.Floer.MinimalDiscSimplicityRegularValues
import JainFirst.MaslovTwoEvaluationCompactness

/-!
# The compact-pair minimal-disc simplicity interface

`MinimalDiscSimplicityScoped` retains all seven instances omitted by the v1 card. Its body
is unchanged, and the equivalence with the v1 conclusion is proved under those instances.

The conditional reduction below removes the regular-value and omitted-regular-point
hypotheses from the previous comparison-region reduction. The remaining geometric input
still asks for a comparison disc or sphere. No relative-frame decomposition is asserted.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- The minimal-area simplicity card for a compact finite-dimensional smooth Lagrangian pair.
Every compactness, dimension, boundaryless-model and source-manifold instance is explicitly
bound here so it is retained in the exported signature. -/
def MinimalDiscSimplicityScoped
    [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ F] [I'.Boundaryless] [CompactSpace N] [IsManifold I' ∞ N]
    (_hL : hform.IsLagrangianEmbedding I' j) : Prop :=
  ∀ (J : SmoothAlmostComplexStructure I M) (A : ℝ), form.Compatible J → 0 < A →
    (∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → A ≤ u.val.area form) →
    (∀ u : HolomorphicSphere J, (∃ x y, u.val x ≠ u.val y) → A < u.area form) →
    ∀ u : HolomorphicDisc I (range j) J, u.val.area form = A → u.val.Simple

/-- Under the intended compact-pair instances, the corrected card has exactly the v1 body. -/
theorem minimalDiscSimplicityScoped_iff_v1
    [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ F] [I'.Boundaryless] [CompactSpace N] [IsManifold I' ∞ N]
    (hL : hform.IsLagrangianEmbedding I' j) :
    MinimalDiscSimplicityScoped hL ↔ MinimalDiscSimplicity hL := Iff.rfl

variable {L : Set M} {J : SmoothAlmostComplexStructure I M}

/-- Geometric comparison data for a disc. A comparison disc is covered almost everywhere
from an open part of the original source, leaving a nonempty open patch unused. A comparison
sphere is covered almost everywhere in its affine source. This predicate does not assert
that such data exist. -/
def Disc.HasComparisonRegion (u : Disc I L) (J : SmoothAlmostComplexStructure I M) : Prop :=
  (∃ (v : HolomorphicDisc I L J) (U W : Set ℂ) (p : ℂ → ℂ),
    v.val.Nonconstant ∧ IsOpen U ∧ U ⊆ openDisc ∧ DifferentiableOn ℂ p U ∧
    volume (closedDisc \ p '' U) = 0 ∧ EqOn (v.val ∘ p) u U ∧
    IsOpen W ∧ W ⊆ openDisc ∧ Disjoint U W ∧ W.Nonempty) ∨
  (∃ (v : HolomorphicSphere J) (U : Set ℂ) (p : ℂ → ℂ),
    (∃ x y, v.val x ≠ v.val y) ∧ IsOpen U ∧ U ⊆ openDisc ∧
    DifferentiableOn ℂ p U ∧ volume (p '' U)ᶜ = 0 ∧
    EqOn (fun w : ℂ ↦ v.val (p w : OnePoint ℂ)) u U)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Comparison regions give an actual nonconstant disc of strictly smaller area or an actual
nonconstant sphere of no greater area. Regular coverage and a regular point in the omitted
patch are conclusions of the preceding analytic lemmas. -/
theorem Disc.exists_smaller_curve_of_comparison_region (u : Disc I L)
    (hu : u.IsHolomorphic J) (hnc : u.Nonconstant) (hJ : form.Tames J)
    (hregion : u.HasComparisonRegion J) :
    (∃ v : HolomorphicDisc I L J, v.val.Nonconstant ∧ v.val.area form < u.area form) ∨
      (∃ v : HolomorphicSphere J, (∃ x y, v.val x ≠ v.val y) ∧ v.area form ≤ u.area form) := by
  rcases hregion with ⟨v, U, W, p, hv, hU, hUD, hp, hcover, hfac, hW, hWD, hdisj, hne⟩ |
    ⟨v, U, p, hv, hU, hUD, hp, hcover, hfac⟩
  · have hboundary : volume (closedDisc \ interior closedDisc) = 0 := by
      rw [closedDisc, interior_closedBall _ one_ne_zero, closedBall_sdiff_ball]
      exact volume.addHaar_sphere _ _
    obtain ⟨s, f, hs, hsD, hfull, hf, hinj, hfU, hright⟩ :=
      exists_conformal_section_ae_of_image_cover hU hp hboundary hcover
    obtain ⟨z, hz, hd⟩ := hu.exists_regular_mem_open hnc hW hWD hne
    have heq : EqOn (u ∘ f) v.val s := fun _ hy ↦
      (hfac (hfU hy)).symm.trans (congrArg (v.val : ℂ → M) (hright hy))
    exact Or.inl ⟨v, hv, u.area_lt_of_conformal_lift v.val hu hJ hs hsD hfull hf hinj
      (fun _ hy ↦ hUD (hfU hy)) heq hW hWD (hdisj.mono_left hfU.image_subset) hz hd⟩
  · obtain ⟨s, f, hs, -, hfull, hf, hinj, hfU, hright⟩ :=
      exists_conformal_section_ae_of_image_cover (t := univ) hU hp (by simp)
        (by simpa only [compl_eq_univ_sdiff] using hcover)
    have heq : EqOn (u ∘ f) (fun z : ℂ ↦ v.val (z : OnePoint ℂ)) s := fun _ hy ↦
      (hfac (hfU hy)).symm.trans (congrArg (fun z : ℂ ↦ v.val (z : OnePoint ℂ)) (hright hy))
    exact Or.inr ⟨v, hv, v.area_le_of_conformal_lift u hu hJ hs
      (by simpa only [compl_eq_univ_sdiff] using hfull) hf hinj
      (fun _ hy ↦ hUD (hfU hy)) heq⟩

/-- At the first positive disc area, a strict sphere gap rules out comparison regions for
a nonsimple disc. Constructing such a region from nonsimplicity remains an explicit premise. -/
theorem HolomorphicDisc.simple_of_minimal_area_of_comparison_region
    (u : HolomorphicDisc I L J) (hJ : form.Tames J) {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I L J, v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J, (∃ x y, v.val x ≠ v.val y) → A < v.area form)
    (harea : u.val.area form = A) (hregion : ¬u.val.Simple → u.val.HasComparisonRegion J) :
    u.val.Simple := by
  by_contra hsimple
  have hnc : u.val.Nonconstant := by
    by_contra hnc
    exact hA.ne' (harea.symm.trans (u.val.area_eq_zero_of_not_nonconstant hnc))
  rcases u.val.exists_smaller_curve_of_comparison_region u.property hnc hJ (hregion hsimple) with
    ⟨v, hv, hlt⟩ | ⟨v, hv, hle⟩
  · exact (hdisc v hv).not_gt (hlt.trans_eq harea)
  · exact (hsphere v hv).not_ge (hle.trans_eq harea)

variable [CompactSpace M] [FiniteDimensional ℝ F] [I'.Boundaryless]
  [CompactSpace N] [IsManifold I' ∞ N]

/-- The corrected scoped card follows conditionally from comparison regions. The only open
geometric premise is the displayed extraction of a comparison region from a nonsimple disc. -/
theorem minimalDiscSimplicityScoped_of_comparison_regions
    (hL : hform.IsLagrangianEmbedding I' j)
    (hregions : ∀ (J : SmoothAlmostComplexStructure I M), form.Compatible J →
      ∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → ¬u.val.Simple →
        u.val.HasComparisonRegion J) : MinimalDiscSimplicityScoped hL := by
  intro J A hJ hA hdisc hsphere u harea
  apply u.simple_of_minimal_area_of_comparison_region hJ.tames hA hdisc hsphere harea
  intro hsimple
  have hnc : u.val.Nonconstant := by
    by_contra hnc
    exact hA.ne' (harea.symm.trans (u.val.area_eq_zero_of_not_nonconstant hnc))
  exact hregions J hJ u hnc hsimple

/-- Under all compact-pair instances, the same comparison-region premise gives exactly the
v1-style conclusion. This theorem does not drop the instances used by that premise's proof. -/
theorem minimalDiscSimplicity_v1_of_comparison_regions
    (hL : hform.IsLagrangianEmbedding I' j)
    (hregions : ∀ (J : SmoothAlmostComplexStructure I M), form.Compatible J →
      ∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → ¬u.val.Simple →
        u.val.HasComparisonRegion J) : MinimalDiscSimplicity hL :=
  (minimalDiscSimplicityScoped_iff_v1 hL).1
    (minimalDiscSimplicityScoped_of_comparison_regions hL hregions)

/-- For a compact monotone pair, Maslov index two gives the minimal area `2τ`. The actual
integral-to-Maslov identity, strict sphere gap and comparison-region extraction are explicit
inputs. Positivity of every nonconstant disc is supplied by the integrated energy-gap theorem. -/
theorem HolomorphicDisc.simple_of_maslovTwo_of_comparison_region
    (hL : hform.IsLagrangianEmbedding I' j) (hJ : form.Compatible J)
    {τ : ℝ} (hτ : 0 < τ) (μ : DiscClass (range j) →+ ℤ)
    (hmin : ∀ B, 0 < μ B → 2 ≤ μ B)
    (harea : ∀ v : HolomorphicDisc I (range j) J,
      v.val.area form = τ * (μ v.val.relClass : ℝ))
    (hsphere : ∀ v : HolomorphicSphere J, (∃ x y, v.val x ≠ v.val y) → 2 * τ < v.area form)
    (u : HolomorphicDisc I (range j) J) (hμ : μ u.val.relClass = 2)
    (hregion : ¬u.val.Simple → u.val.HasComparisonRegion J) : u.val.Simple := by
  apply u.simple_of_minimal_area_of_comparison_region hJ.tames (mul_pos (by norm_num) hτ)
    (fun v hv ↦ v.two_mul_monotonicity_le_area hL hJ.tames hτ μ hmin harea hv)
    hsphere _ hregion
  rw [harea u, hμ]
  norm_num
  ring

end JainFirst.Floer
