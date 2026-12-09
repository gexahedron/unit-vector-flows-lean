module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalParentPatchSeparation
public import JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction

/-! The original finite forest and each actual descendant replacement
provide the true continuous parent convergence on its regular compact
windows. Nothing in a patched carrier is asserted to solve a PDE. -/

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

theorem original_packed_parent_regular_reads_preserved_by_child_patches
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent,q j))
    (R : J → ℝ)
    (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop, ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j * |P.scale (child j) n| < dist z (P.center (child j) n)) →
        signedStripPhysicalMap (w n) (L z) = stripMap (u (P.subsequence n)).map (L z))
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
  have hWidth (j : J) : Tendsto (fun n ↦ (R j * |P.scale (child j) n|)/|P.scale parent n|)
      atTop (𝓝 0) := by
    have h := (T.forest.parent_site (hParent j)).2.2.2.2
    change Tendsto (fun n ↦ P.scale (child j) n / P.scale parent n) atTop (𝓝 0) at h
    simpa only [abs_div,abs_zero,mul_zero,mul_div_assoc] using h.abs.const_mul (R j)
  have hSep : ∀ᶠ n in atTop, ∀ j z, z ∈ A →
      R j * |P.scale (child j) n| < dist (aff (P.center parent n) (P.scale parent n) z) (P.center (child j) n) :=
    Filter.eventually_all.2 (fun j ↦ actual_affine_child_patch_separated_from_fixed_parent_test hA
      (fun hq ↦ (hAS hq).2 (T.forest.parent_site (hParent j)).1)
      (P.scale_nonzero parent) (T.forest.parent_site (hParent j)).2.2.2.1 (hWidth j))
  rw [Metric.tendstoUniformlyOn_iff] at hNative ⊢
  intro ε hε
  filter_upwards [hOutside,hInside,hSep,hNative ε hε] with n hN hI hS hClose z hz
  rw [hN _ (hI z hz) (fun j ↦ hS j z hz)]
  exact hClose z hz

theorem original_packed_parent_patched_values_away_from_attachments
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (child : J → Fin N) (q : J → ℂ)
    (hParent : ∀ j, T.forest.parent (child j) = some (parent,q j))
    (R : J → ℝ)
    (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop, ∀ z : ℂ, L z ∈ closedStrip →
      (∀ j, R j * |P.scale (child j) n| < dist z (P.center (child j) n)) →
        signedStripPhysicalMap (w n) (L z) = stripMap (u (P.subsequence n)).map (L z)) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n) (L (aff (P.center parent n) (P.scale parent n) z)))
      (P.map parent) atTop (P.domain parent \ (P.attachment parent : Set ℂ)) := by
  have hS : IsClosed (P.domain parent) := by
    rcases P.domain_native parent with h | h
    · rw [h]; exact isClosed_univ
    · rw [h]; exact isClosed_le continuous_const Complex.continuous_im
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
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
  have h := original_packed_parent_regular_reads_preserved_by_child_patches T parent child q hParent R w hOutside hA hAS
  exact ⟨A,hAnear,Metric.tendstoUniformlyOn_iff.1 h ε hε⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_regular_reads_preserved_by_child_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_regular_reads_preserved_by_child_patches

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_patched_values_away_from_attachments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_patched_values_away_from_attachments
