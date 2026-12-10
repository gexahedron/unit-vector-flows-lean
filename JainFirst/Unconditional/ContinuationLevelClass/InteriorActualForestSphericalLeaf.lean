module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorFixedSphericalLeaf
import all JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeat
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes

/-! The actual matched forest's unpunctured spherical leaf has its
own supports cut from the very same original selected physical strip.
The theorem's class term is the already fixed original tree operand. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI


variable {E H M W V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [LocallyCompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {data : ι → ContinuationData form} {site : ι → ℝ × ℝ} {filled : ι → M}

theorem fixed_matched_forest_original_sphere_leaf_excision
    (ret : SquareNeighborhoodRetracts M W lo hi)
    (T : OriginalRescaledMatchedBubbleTrees P (fun j ↦ ⟨data j,site j,lo,hi,filled j⟩))
    (i : Fin N) (hZ : P.attachment i = ∅)
    (s : HolomorphicSphere ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i)))) (hn : ∃ x y, s.val x ≠ s.val y) (ha : 0 < s.area form)
    (hSame : T.forest.bubble i =
      NativeFrozenBubblePayload.sphere (D := data (T.forest.root i)) (p := site (T.forest.root i))
        (lower := lo) (upper := hi) s hn ha)
    (ψ : OpenPartialHomeomorph M V) (hp : s.val OnePoint.infty ∈ ψ.source) (Rmin : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > max Rmin 0, ∀ᶠ n in atTop, ∃ w : C(Sq,M), ∃ h₀ : ∀ t, w (t,0) ∈ lo,
      ∃ h₁ : ∀ t, w (t,1) ∈ hi,
      (∀ t : CI, w (0,t) = (u (P.subsequence n)).map (0,t) ∧
        w (1,t) = (u (P.subsequence n)).map (1,t)) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        R * |P.scale i n| ≤ interiorPhysicalRadius (P.center i n).re (P.center i n).im z →
        signedStripPhysicalMap w z = signedStripPhysicalMap (u (P.subsequence n)).map z) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        interiorPhysicalRadius (P.center i n).re (P.center i n).im z ≤ R * |P.scale i n| →
        dist (signedStripPhysicalMap w z) (s.val OnePoint.infty) < ε) ∧
      (u (P.subsequence n)).polygonClass =
        signedSquareClass (stripLabels lo hi) false true w h₀ h₁ +
          T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i := by
  have hS : P.domain i = (univ : Set ℂ) := by
    simpa only [hSame,NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hClear : NativePlaneClearance (P.center i) (P.scale i) :=
    native_plane_clearance_of_trimmed_containment (P.center i) (P.scale i)
      (P.attachment i) (P.scale_nonzero i) (by
        intro A hA hSub
        have hSub' : A ⊆ P.domain i \ (P.attachment i : Set ℂ) := by
          rw [hS]
          exact hSub
        obtain ⟨k,hk⟩ := (compact_subset_eventually_trimmedBubbleDomain
          hA (P.attachment i) hSub').exists
        filter_upwards [P.native_test k i] with n hz
        have hFoot : physicalBubbleFootprint (P.center i n) (P.scale i n) A ⊆
            physicalBubbleFootprint (P.center i n) (P.scale i n)
              (trimmedBubbleDomain (P.domain i) (P.attachment i) k) :=
          image_mono (image_mono hk)
        exact hFoot.trans hz)
  let b : NativeFrozenBubblePayload (data (T.forest.root i)) (site (T.forest.root i)) lo hi :=
    T.forest.bubble i
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center i) (P.scale i)
      (P.map i) (univ : Set ℂ) (∅ : Finset ℂ) := by
    simpa only [hS,hZ] using T.maps i
  have hCurve : EqOn b.affineMap (P.map i) (univ : Set ℂ) := by
    simpa only [b,hS] using (T.forest.curve_exact i).symm
  have hNode : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i =
      b.frozenLabelledClass := rfl
  rw [hNode]
  exact native_fixed_continuation_exact_controlled_spherical_leaf_class_excision
    ret b hCurve hMap hClear (P.scale_nonzero i) s hn ha hSame ψ hp Rmin hε

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_sphere_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_sphere_leaf_excision
