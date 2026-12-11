module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalParentPatchSeparation
public import JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Actual child cuts shrink to their unchanged parent attachments

The same signed affine identity used for preservation away from the cuts
also bounds every point inside a cut. The actual forest supplies the
normalized child-center limit; the existing slow-radius diagonal supplies
the relative support-width limit. Thus the geometric shrinking input for
matched-cap restoration concerns the original attachment coordinates.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- A physical child support whose relative width vanishes shrinks to
its actual attachment in the signed parent chart. No positivity of the
parent scale or of the support-width sequence is silently assumed. -/
theorem actual_affine_child_support_shrinks_to_attachment
    {c a : ℕ → ℂ} {r b : ℕ → ℝ} {q : ℂ}
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hAt : Tendsto (fun n ↦ (a n-c n)/(r n:ℂ)) atTop (𝓝 q))
    (hWidth : Tendsto (fun n ↦ b n/|r n|) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ z : ℂ,
      dist (StableExtraction.planeRescale (c n) (r n) z) (a n) ≤ b n →
        dist z q < δ := by
  intro δ hδ
  filter_upwards [hr,
    hAt.eventually (ball_mem_nhds _ (half_pos hδ)),
    hWidth.eventually (Iio_mem_nhds (half_pos hδ))]
    with n hn hCenter hSize z hz
  let w := (a n-c n)/(r n:ℂ)
  have hCenter' : dist w q < δ/2 := hCenter
  have hr' : (r n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hPhys :
      dist (StableExtraction.planeRescale (c n) (r n) z) (a n) =
        |r n| * dist z w := by
    have hW : (r n:ℂ)*w = a n-c n := by
      dsimp only [w]
      field_simp [hr']
    rw [dist_eq_norm,dist_eq_norm,StableExtraction.planeRescale,Complex.real_smul,
      show c n+(r n:ℂ)*z-a n = (r n:ℂ)*(z-w) by rw [mul_sub,hW]; abel,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [hPhys] at hz
  have hRelative : dist z w ≤ b n / |r n| :=
    (le_div_iff₀ (abs_pos.2 hn)).2 (by simpa only [mul_comm] using hz)
  have hTri := dist_triangle z w q
  linarith

local notation "CI" => ChordInterval

variable {E H M ι J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- The matched forest and the same slow physical support radii provide
the precise shrinking-cut premise consumed by parent restoration. The
support bound is purely geometric and may describe discs, rectangles,
or any subsets of their physical bounding balls. -/
theorem original_parent_child_cuts_shrink_to_actual_attachments
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent,q j))
    (R : J → ℕ → ℝ)
    (hWidth : ∀ j, Tendsto
      (fun n ↦ (R j n * |P.scale (child j) n|) / |P.scale parent n|)
      atTop (𝓝 0))
    (cut : J → ℕ → Set ℂ)
    (hSupport : ∀ j, ∀ᶠ n in atTop, ∀ z ∈ cut j n,
      dist (StableExtraction.planeRescale (P.center parent n) (P.scale parent n) z)
        (P.center (child j) n) ≤ R j n * |P.scale (child j) n|) :
    ∀ j, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ z ∈ cut j n, dist z (q j) < δ := by
  intro j δ hδ
  have hAt := (T.forest.parent_site (hParent j)).2.2.2.1
  have hShrink := actual_affine_child_support_shrinks_to_attachment
    (P.scale_nonzero parent) hAt (hWidth j) δ hδ
  filter_upwards [hShrink,hSupport j] with n hn hSupportn z hz
  exact hn z (hSupportn z hz)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.actual_affine_child_support_shrinks_to_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.actual_affine_child_support_shrinks_to_attachment

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_parent_child_cuts_shrink_to_actual_attachments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_parent_child_cuts_shrink_to_actual_attachments
