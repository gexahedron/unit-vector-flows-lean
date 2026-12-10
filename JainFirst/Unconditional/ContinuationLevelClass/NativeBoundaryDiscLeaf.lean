module

public import JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscUpperExcision
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
public import JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdges
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam

/-!
# Exact disc classes of original matched continuation leaves

The same original forest, subsequence, affine centers, signed scales,
frozen discs, and integral node classes are retained. The hypotheses here
are the actual unpunctured leaf readback and native signed-edge geometry.
The conclusion constructs a continuous complement; it does not assert a
Floer equation for that complement or class conservation for the forest.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 Floer.StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "CL" => Complex.equivRealProdCLM

variable {E H M F H' B W ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I' ∞ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {data : ι → ContinuationData form} {site : ι → ℝ × ℝ} {filled : ι → M}

/-- Excise the actual lower disc leaf, retaining its original signed
chart and positively oriented node class in the same fixed labelled pair. -/
theorem fixed_matched_forest_original_lower_disc_leaf_excision
    (ret : SquareNeighborhoodRetracts M W lo hi) (hClosed : IsClosed lo)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : lo = range j)
    (T : OriginalRescaledMatchedBubbleTrees P (fun z ↦ ⟨data z,site z,lo,hi,filled z⟩))
    (i : Fin N) (hZ : P.attachment i = ∅)
    (d : HolomorphicDisc I lo ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 0)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc false hp d hn ha)
    (hEdge : NativeLiteralEdge (P.center i) false)
    (hSign : ∀ᶠ n in atTop, 0 < P.scale i n)
    (hScale : Tendsto (P.scale i) atTop (𝓝 0))
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R),
      ∀ᶠ n in atTop, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i n).re-(P.scale i n)*R)
        let b := stripParameter ((P.center i n).re+(P.scale i n)*R)
        let m := chordParameter ((P.scale i n)*R)
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (P.center i n).re (P.scale i n) z) =
            (u (P.subsequence n)).map (lowerSeamSquareRead (P.center i n).re (P.scale i n) z)) ∧
        (∀ t, k (0,t) = (u (P.subsequence n)).map (0,t) ∧
          k (1,t) = (u (P.subsequence n)).map (1,t)) ∧
        (∀ x, k (x,1) = (u (P.subsequence n)).map (x,1)) ∧
        (u (P.subsequence n)).polygonClass =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i ∧
        (∀ z : Sq, dist (g z) ((u (P.subsequence n)).map z) < κ) ∧
        (∀ z ∈ lowerRectangleExterior l b m,
          dist (k z) ((u (P.subsequence n)).map z) < κ) := by
  have hS : P.domain i = boundaryHalfPlane := by
    simpa only [hSame, NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hV : TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center i) (P.scale i))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    have H := (T.maps i).values
    rw [hS,hZ,Finset.coe_empty,sdiff_empty] at H
    apply H.congr_right
    intro z hz
    have Hc := T.forest.curve_exact i (hS.symm ▸ hz)
    simpa only [hSame,NativeFrozenBubblePayload.affineMap] using Hc
  have hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ (u (P.subsequence n)).map (lowerSeamSquareRead (P.center i n).re (P.scale i n) z))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    apply hV.congr_inseparable
    filter_upwards [hEdge] with n he z _hz
    apply Inseparable.of_eq
    have hChart : planeRescale (P.center i n) (P.scale i n) z =
        boundaryAffine false (P.center i n).re (P.scale i n) z := by
      apply Complex.ext <;>
        simp [planeRescale,Complex.real_smul,boundaryAffine,he] <;> ring
    unfold nativeOriginalPhysicalAffineMap
    rw [hChart]
    rfl
  obtain ⟨r,hr,hRmin,R,hrR,hExc⟩ := signed_square_lower_disc_class_excision
    ret hClosed hj hL (fun n ↦ (u (P.subsequence n)).map)
    (fun n ↦ (u (P.subsequence n)).atLower) (fun n ↦ (u (P.subsequence n)).atUpper)
    d.val (fun n ↦ (P.center i n).re) (P.scale i) hSign hScale hConv Rmin hκ
  have hNode : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i =
      lowerNativeDiscLabelClass lo hi d.val.relClass := by
    change (T.forest.bubble i).frozenLabelledClass = _
    rw [hSame]
    rfl
  refine ⟨r,hr,hRmin,R,hrR,?_⟩
  filter_upwards [hExc] with n hE
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,hClass,hNear,hExterior⟩ := hE
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,?_,hNear,hExterior⟩
  rw [continuation_polygonClass_eq_signedSquareClass, hNode]
  have H := sub_eq_iff_eq_add.mp hClass
  simpa only [add_comm] using H

/-- Excise the actual upper disc leaf, retaining its original signed
chart and positively oriented node class in the same fixed labelled pair. -/
theorem fixed_matched_forest_original_upper_disc_leaf_excision
    (ret : SquareNeighborhoodRetracts M W lo hi) (hClosed : IsClosed hi)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : hi = range j)
    (T : OriginalRescaledMatchedBubbleTrees P (fun z ↦ ⟨data z,site z,lo,hi,filled z⟩))
    (i : Fin N) (hZ : P.attachment i = ∅)
    (d : HolomorphicDisc I hi ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 1)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc true hp d hn ha)
    (hEdge : NativeLiteralEdge (P.center i) true)
    (hSign : ∀ᶠ n in atTop, P.scale i n < 0)
    (hScale : Tendsto (P.scale i) atTop (𝓝 0))
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R),
      ∀ᶠ n in atTop, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i n).re-(-P.scale i n)*R)
        let b := stripParameter ((P.center i n).re+(-P.scale i n)*R)
        let m := chordParameter (1-(-P.scale i n)*R)
        (∀ z ∈ Icc l b ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (upperSeamSquareRead (P.center i n).re (-P.scale i n) z) =
            (u (P.subsequence n)).map (upperSeamSquareRead (P.center i n).re (-P.scale i n) z)) ∧
        (∀ t, k (0,t) = (u (P.subsequence n)).map (0,t) ∧
          k (1,t) = (u (P.subsequence n)).map (1,t)) ∧
        (∀ x, k (x,0) = (u (P.subsequence n)).map (x,0)) ∧
        (u (P.subsequence n)).polygonClass =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i ∧
        (∀ z : Sq, dist (g z) ((u (P.subsequence n)).map z) < κ) ∧
        (∀ z ∈ upperRectangleExterior l b m,
          dist (k z) ((u (P.subsequence n)).map z) < κ) := by
  have hS : P.domain i = boundaryHalfPlane := by
    simpa only [hSame, NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hV : TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center i) (P.scale i))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    have H := (T.maps i).values
    rw [hS,hZ,Finset.coe_empty,sdiff_empty] at H
    apply H.congr_right
    intro z hz
    have Hc := T.forest.curve_exact i (hS.symm ▸ hz)
    simpa only [hSame,NativeFrozenBubblePayload.affineMap] using Hc
  have hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ (u (P.subsequence n)).map (upperSeamSquareRead (P.center i n).re (-P.scale i n) z))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    apply hV.congr_inseparable
    filter_upwards [hEdge] with n he z _hz
    apply Inseparable.of_eq
    have hChart : planeRescale (P.center i n) (P.scale i n) z =
        boundaryAffine true (P.center i n).re (-P.scale i n) z := by
      apply Complex.ext <;>
        simp [planeRescale,Complex.real_smul,boundaryAffine,he] <;> ring
    unfold nativeOriginalPhysicalAffineMap
    rw [hChart]
    rfl
  have hPositive : ∀ᶠ n in atTop, 0 < -P.scale i n := hSign.mono fun _ h ↦ neg_pos.mpr h
  have hZero : Tendsto (fun n ↦ -P.scale i n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hScale.neg
  obtain ⟨r,hr,hRmin,R,hrR,hExc⟩ := signed_square_upper_disc_class_excision
    ret hClosed hj hL (fun n ↦ (u (P.subsequence n)).map)
    (fun n ↦ (u (P.subsequence n)).atLower) (fun n ↦ (u (P.subsequence n)).atUpper)
    d.val (fun n ↦ (P.center i n).re) (fun n ↦ -P.scale i n) hPositive hZero hConv Rmin hκ
  have hNode : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i =
      upperNativeDiscLabelClass lo hi d.val.relClass := by
    change (T.forest.bubble i).frozenLabelledClass = _
    rw [hSame]
    rfl
  refine ⟨r,hr,hRmin,R,hrR,?_⟩
  filter_upwards [hExc] with n hE
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,hClass,hNear,hExterior⟩ := hE
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,?_,hNear,hExterior⟩
  rw [continuation_polygonClass_eq_signedSquareClass, hNode]
  have H := sub_eq_iff_eq_add.mp hClass
  simpa only [add_comm] using H

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_lower_disc_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_lower_disc_leaf_excision

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_upper_disc_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_upper_disc_leaf_excision
