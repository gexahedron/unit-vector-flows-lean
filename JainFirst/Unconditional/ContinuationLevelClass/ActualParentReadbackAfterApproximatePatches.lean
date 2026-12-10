module

public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterPatches
public import JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction
import Mathlib.Tactic.Linarith

/-!
# Parent convergence after vanishing-error child excisions

Boundary-disc excision constructs a complement which is uniformly close
to the original map outside its child rectangles, while allowing a small
seam perturbation there. Exact exterior equality is unnecessary: an error
tending to zero preserves the same physical parent convergence. The child
radii may grow on the chosen diagonal, provided their physical widths
still vanish relative to the parent scale. No patched square is required
to solve a differential equation.
-/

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

variable {E H M ι J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Finite J]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

theorem original_packed_parent_regular_reads_preserved_by_vanishing_child_changes
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent,q j))
    (R : J → ℕ → ℝ)
    (hWidth : ∀ j, Tendsto (fun n ↦ (R j n * |P.scale (child j) n|)/|P.scale parent n|)
      atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop, ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j n * |P.scale (child j) n| < dist z (P.center (child j) n)) →
        dist (signedStripPhysicalMap (w n) (L z)) (stripMap (u (P.subsequence n)).map (L z)) ≤ ε n)
    {A : Set ℂ} (hA : IsCompact A) (hAS : A ⊆ P.domain parent \ (P.attachment parent : Set ℂ)) :
    TendstoUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n) (L (aff (P.center parent n) (P.scale parent n) z)))
      (P.map parent) atTop A := by
  have hNative := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1
    ((T.maps parent).values.mono hAS)
  obtain ⟨m,hm⟩ := (compact_subset_eventually_trimmedBubbleDomain hA (P.attachment parent) hAS).exists
  have hInside : ∀ᶠ n in atTop, ∀ z ∈ A,
      L (aff (P.center parent n) (P.scale parent n) z) ∈ closedStrip := by
    filter_upwards [P.native_test m parent] with n hn z hz
    apply hn
    exact ⟨_,⟨z,hm hz,by simp only [StableExtraction.planeRescale,Complex.real_smul]⟩,rfl⟩
  have hSep : ∀ᶠ n in atTop, ∀ j z, z ∈ A →
      R j n * |P.scale (child j) n| < dist (aff (P.center parent n) (P.scale parent n) z) (P.center (child j) n) :=
    Filter.eventually_all.2 (fun j ↦ actual_affine_child_patch_separated_from_fixed_parent_test hA
      (fun hq ↦ (hAS hq).2 (T.forest.parent_site (hParent j)).1)
      (P.scale_nonzero parent) (T.forest.parent_site (hParent j)).2.2.2.1 (hWidth j))
  rw [Metric.tendstoUniformlyOn_iff] at hNative ⊢
  intro δ hδ
  filter_upwards [hOutside,hInside,hSep,hNative (δ/2) (half_pos hδ),
    hε.eventually (Iio_mem_nhds (half_pos hδ))] with n hN hI hS hClose hError z hz
  have hPatch := hN _ (hI z hz) (fun j ↦ hS j z hz)
  have hLimit := hClose z hz
  dsimp only [nativeOriginalPhysicalAffineMap] at hLimit
  have hTri := dist_triangle (P.map parent z)
    (stripMap (u (P.subsequence n)).map (L (aff (P.center parent n) (P.scale parent n) z)))
    (signedStripPhysicalMap (w n) (L (aff (P.center parent n) (P.scale parent n) z)))
  rw [dist_comm (stripMap (u (P.subsequence n)).map
    (L (aff (P.center parent n) (P.scale parent n) z)))] at hTri
  exact hTri.trans_lt (by linarith only [hLimit,hPatch,hError])

theorem original_packed_parent_approximate_values_away_from_attachments
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent,q j))
    (R : J → ℕ → ℝ)
    (hWidth : ∀ j, Tendsto (fun n ↦ (R j n * |P.scale (child j) n|)/|P.scale parent n|)
      atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop, ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j n * |P.scale (child j) n| < dist z (P.center (child j) n)) →
        dist (signedStripPhysicalMap (w n) (L z)) (stripMap (u (P.subsequence n)).map (L z)) ≤ ε n) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n) (L (aff (P.center parent n) (P.scale parent n) z)))
      (P.map parent) atTop (P.domain parent \ (P.attachment parent : Set ℂ)) := by
  have hS : IsClosed (P.domain parent) := by
    rcases P.domain_native parent with h | h
    · rw [h]; exact isClosed_univ
    · rw [h]; exact isClosed_le continuous_const Complex.continuous_im
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro δ hδ x hx
  have hF : IsOpen ((P.attachment parent : Set ℂ)ᶜ) :=
    (P.attachment parent).finite_toSet.isClosed.isOpen_compl
  obtain ⟨b,hb,hbF⟩ := Metric.mem_nhds_iff.1 (hF.mem_nhds hx.2)
  let A := P.domain parent ∩ closedBall x (b/2)
  have hA : IsCompact A := (isCompact_closedBall x (b/2)).inter_left hS
  have hAS : A ⊆ P.domain parent \ (P.attachment parent : Set ℂ) :=
    fun z hz ↦ ⟨hz.1,hbF (mem_ball.2 ((mem_closedBall.1 hz.2).trans_lt (half_lt_self hb)))⟩
  have hAnear : A ∈ 𝓝[P.domain parent \ (P.attachment parent : Set ℂ)] x :=
    inter_mem (mem_of_superset self_mem_nhdsWithin sdiff_subset)
      (nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hb)))
  have h := original_packed_parent_regular_reads_preserved_by_vanishing_child_changes T parent child q hParent R hWidth ε hε w hOutside hA hAS
  exact ⟨A,hAnear,Metric.tendstoUniformlyOn_iff.1 h δ hδ⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_regular_reads_preserved_by_vanishing_child_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_regular_reads_preserved_by_vanishing_child_changes

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_approximate_values_away_from_attachments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_approximate_values_away_from_attachments
