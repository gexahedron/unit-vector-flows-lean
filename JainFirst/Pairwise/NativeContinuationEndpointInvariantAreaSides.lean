module

public import JainFirst.Pairwise.NativeContinuationEndpointActualChain
public import JainFirst.Pairwise.StripNativeLabelledClass
public import JainFirst.StripCapsChart
import all JainFirst.Floer.SimplexEdgeCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.Pairwise.StripNativeLabelledClass

/-!
# Intrinsic smooth sides of the actual capped continuation chain

The six horizontal curves are lifted into their original embedded boundary
manifolds. Their smooth singular chains retain the signs of the same three
pieces, and the canonical Boolean-to-two-label reindexing puts that literal
representative in the normal form used by invariant area evaluation.

No endpoint is required to be constant. No area identity, class comparison or
independence of the cut is an input to this construction.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Manifold Set TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst.Pairwise.NativeContinuationEndpointChain

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section OneSide

variable {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {A : Set M} [ChartedSpace H' A]

/-- The literal horizontal curve, read in its original boundary manifold. -/
def smoothSquareSideCurve (f : Point → M) (t : ChordInterval)
    (hmem : ∀ r : ℝ, f (r, t) ∈ A) : ℝ → A :=
  fun r ↦ ⟨f (r, t), hmem r⟩

omit [IsManifold I ∞ M] in
/-- Smoothness is obtained from the actual embedding of the label. -/
theorem contMDiff_smoothSquareSideCurve
    (hL : IsSmoothEmbedding I' I ∞ (Subtype.val : A → M))
    (f : Point → M) (hf : ContMDiff 𝓘(ℝ, Point) I ∞ f)
    (t : ChordInterval) (hmem : ∀ r : ℝ, f (r, t) ∈ A) :
    ContMDiff 𝓘(ℝ, ℝ) I' ∞ (smoothSquareSideCurve f t hmem) := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Point) ∞
      (fun r : ℝ ↦ (r, (t : ℝ))) :=
    (show ContDiff ℝ ∞ (fun r : ℝ ↦ (r, (t : ℝ))) from
      contDiff_id.prodMk contDiff_const).contMDiff
  exact contMDiff_stripCap_labelCurve hL (hf.comp hline) hmem

/-- The smooth singular edge of that same intrinsic curve. -/
def smoothSquareSideChain
    (hL : IsSmoothEmbedding I' I ∞ (Subtype.val : A → M))
    (f : Point → M) (hf : ContMDiff 𝓘(ℝ, Point) I ∞ f)
    (t : ChordInterval) (hmem : ∀ r : ℝ, f (r, t) ∈ A) :
    (Cₘ I' A).X 1 :=
  ((smoothSingularSubcomplex I' A : SSet).ιChainComplex (R := Zₘ)
    (intervalEdge isOpen_univ (subset_univ _)
      (contMDiff_smoothSquareSideCurve hL f hf t hmem).contMDiffOn)).hom 1

end OneSide

section SideInclusion

variable {O F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : O → Set M} {a : O} [ChartedSpace H' (L a)]

/-- Forgetting intrinsic smoothness gives exactly the original labelled side,
with the same orientation and parametrization. -/
theorem smoothChainInclusion_smoothSquareSideChain
    (hL : IsSmoothEmbedding I' I ∞ (Subtype.val : L a → M))
    (f : Point → M) (hf : ContMDiff 𝓘(ℝ, Point) I ∞ f)
    (t : ChordInterval) (hmem : ∀ r : ℝ, f (r, t) ∈ L a) :
    (PolygonClass.smoothChainInclusion (N := L a) I').f 1
        (smoothSquareSideChain hL f hf t hmem) =
      simplexChain ((signedSquareSide L a (smoothSquareRestriction f hf) t
        (fun s ↦ hmem s)).comp orientedEdge) := by
  apply smoothChainInclusion_intervalEdge isOpen_univ (subset_univ _)
    (contMDiff_smoothSquareSideCurve hL f hf t hmem).contMDiffOn
  intro z
  apply Subtype.ext
  rfl

end SideInclusion

section NativeSides

variable {L₀ L₁ : Set M} {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, TopologicalSpace (H' j)]

namespace SmoothCappedWindow

variable (C : SmoothCappedWindow I (stripLabels L₀ L₁))
  (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (nativeTwoLabels L₀ L₁ j)]
  (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞
    (Subtype.val : nativeTwoLabels L₀ L₁ j → M))

/-- The lower intrinsic chain, retaining the signs of the three pieces. -/
def lowerSmoothChain : (Cₘ (I' 0) (nativeTwoLabels L₀ L₁ 0)).X 1 :=
  smoothSquareSideChain (hL 0) C.negative C.negative_smooth 0 C.negative_lower +
    smoothSquareSideChain (hL 0) C.window C.window_smooth 0 C.window_lower -
    smoothSquareSideChain (hL 0) C.positive C.positive_smooth 0 C.positive_lower

/-- The upper intrinsic chain has the same piece signs; its boundary
orientation is reversed when inserted in the relative representative. -/
def upperSmoothChain : (Cₘ (I' 1) (nativeTwoLabels L₀ L₁ 1)).X 1 :=
  smoothSquareSideChain (hL 1) C.negative C.negative_smooth 1 C.negative_upper +
    smoothSquareSideChain (hL 1) C.window C.window_smooth 1 C.window_upper -
    smoothSquareSideChain (hL 1) C.positive C.positive_smooth 1 C.positive_upper

/-- Boolean labels are reindexed bijectively on each actual signed square. -/
theorem nativeClassUnrelabel_signedSquare (F : C(Square, M))
    (hLower : ∀ s, F (s, 0) ∈ L₀) (hUpper : ∀ s, F (s, 1) ∈ L₁) :
    nativeClassUnrelabel L₀ L₁
        (signedSquareClass (stripLabels L₀ L₁) false true F hLower hUpper) =
      signedSquareClass (nativeTwoLabels L₀ L₁) 0 1 F hLower hUpper := by
  unfold nativeClassUnrelabel
  rw [signedSquareClass_map]
  rfl

/-- The invariant area evaluator receives the actual ambient chain and the
six actual intrinsic sides. No new relative representative is selected. -/
theorem nativeClassUnrelabel_polygonClass_eq_ofSmoothChains :
    nativeClassUnrelabel L₀ L₁ C.polygonClass =
      PolygonClass.ofChains (X := TopCat.of M) (nativeTwoLabels L₀ L₁)
        ((PolygonClass.smoothChainInclusion (N := M) I).f 2 C.ambientChain)
        (PolygonClass.side (X := TopCat.of M) (nativeTwoLabels L₀ L₁) 0 1
          ((PolygonClass.smoothChainInclusion (N := nativeTwoLabels L₀ L₁ 0) (I' 0)).f 1
            (C.lowerSmoothChain I' hL)) +
        PolygonClass.side (X := TopCat.of M) (nativeTwoLabels L₀ L₁) 1 1
          ((PolygonClass.smoothChainInclusion (N := nativeTwoLabels L₀ L₁ 1) (I' 1)).f 1
            (-C.upperSmoothChain I' hL))) := by
  have hminus := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    C.negative_smooth.contMDiffOn C.negativeSquare (fun _ ↦ rfl)
  have hwindow := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    C.window_smooth.contMDiffOn C.windowSquare (fun _ ↦ rfl)
  have hplus := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    C.positive_smooth.contMDiffOn C.positiveSquare (fun _ ↦ rfl)
  change _ = simplexChain (C.negativeSquare.comp lowerTriangle) -
    simplexChain (C.negativeSquare.comp upperTriangle) at hminus
  change _ = simplexChain (C.windowSquare.comp lowerTriangle) -
    simplexChain (C.windowSquare.comp upperTriangle) at hwindow
  change _ = simplexChain (C.positiveSquare.comp lowerTriangle) -
    simplexChain (C.positiveSquare.comp upperTriangle) at hplus
  rw [polygonClass, map_sub, map_add,
    nativeClassUnrelabel_signedSquare, nativeClassUnrelabel_signedSquare,
    nativeClassUnrelabel_signedSquare]
  simp only [ambientChain, lowerSmoothChain, upperSmoothChain,
    map_add, map_sub, map_neg, hminus, hwindow, hplus,
    smoothChainInclusion_smoothSquareSideChain (L := nativeTwoLabels L₀ L₁) (a := 0) (hL 0),
    smoothChainInclusion_smoothSquareSideChain (L := nativeTwoLabels L₀ L₁) (a := 1) (hL 1)]
  simp only [signedSquareClass, PolygonClass.ofChains, map_add, map_sub, map_neg,
    negativeSquare, windowSquare, positiveSquare]
  abel

end SmoothCappedWindow

end NativeSides

end JainFirst.Pairwise.NativeContinuationEndpointChain
