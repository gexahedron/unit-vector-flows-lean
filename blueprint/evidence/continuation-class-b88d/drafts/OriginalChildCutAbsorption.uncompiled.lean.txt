module

public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentCutShrinking
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-! Finitely many actual child cuts fit into one fixed native parent
core before choosing the larger parent surgery radius. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Shrinking cuts at finitely many fixed attachment coordinates fit
inside a fixed parent ball. The eventual bound is simultaneous for all
children and remains valid for every larger chosen parent radius. -/
theorem finite_shrinking_cuts_eventually_in_fixed_ball
    {J : Type*} [Finite J] (q : J → ℂ) (cut : J → ℕ → Set ℂ)
    (hShrink : ∀ j,∀ δ > 0,∀ᶠ n in atTop,
      ∀ z ∈ cut j n,dist z (q j) < δ) :
    ∃ Rmin > 0,∀ R ≥ Rmin,∀ᶠ n in atTop,
      ∀ j,∀ z ∈ cut j n,‖z‖ < R := by
  obtain ⟨B,hB,hBound⟩ := (Set.finite_range q).isBounded.exists_pos_norm_le
  refine ⟨B+2,by linarith only [hB],?_⟩
  intro R hR
  have hAll : ∀ᶠ n in atTop,∀ j,∀ z ∈ cut j n,dist z (q j) < 1 :=
    Filter.eventually_all.2 fun j ↦ hShrink j 1 zero_lt_one
  filter_upwards [hAll] with n hn j z hz
  have hSmall := hn j z hz
  have hNorm := hBound (q j) (mem_range_self j)
  have hTri := dist_triangle z (q j) (0:ℂ)
  simp only [dist_eq_norm,sub_zero] at hSmall hTri
  linarith only [hSmall,hNorm,hTri,hR]

local notation "CI" => ChordInterval

variable {E H M ι J : Type} [Finite J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- The actual original parent rows and slow support widths produce
that simultaneous core containment on the same supplied strict clock.
This includes former internal nodes and uses no new forest or map. -/
theorem original_parent_child_cuts_eventually_in_fixed_ball
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j,T.forest.parent (child j) = some (parent,q j))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (radius : J → ℕ → ℝ)
    (hWidth : ∀ j,Tendsto
      (fun n ↦ radius j n*|P.scale (child j) (σ n)|/|P.scale parent (σ n)|)
      atTop (𝓝 0))
    (cut : J → ℕ → Set ℂ)
    (hSupport : ∀ j,∀ᶠ n in atTop,∀ z ∈ cut j n,
      dist (StableExtraction.planeRescale (P.center parent (σ n))
        (P.scale parent (σ n)) z) (P.center (child j) (σ n)) ≤
          radius j n*|P.scale (child j) (σ n)|) :
    ∃ Rmin > 0,∀ R ≥ Rmin,∀ᶠ n in atTop,
      ∀ j,∀ z ∈ cut j n,‖z‖ < R := by
  apply finite_shrinking_cuts_eventually_in_fixed_ball q cut
  intro j δ hδ
  have hAt := (T.forest.parent_site (hParent j)).2.2.2.1.comp hσ.tendsto_atTop
  have hShrink := actual_affine_child_support_shrinks_to_attachment
    (hσ.tendsto_atTop.eventually (P.scale_nonzero parent)) hAt (hWidth j) δ hδ
  filter_upwards [hShrink,hSupport j] with n hn hSupportn z hz
  exact hn z (hSupportn z hz)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.finite_shrinking_cuts_eventually_in_fixed_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.finite_shrinking_cuts_eventually_in_fixed_ball

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_parent_child_cuts_eventually_in_fixed_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_parent_child_cuts_eventually_in_fixed_ball
