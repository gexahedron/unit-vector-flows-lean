module

public import JainFirst.Floer.SignedSquareClassCore
public import JainFirst.StripRelativeClassSmooth
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# The relative chain of the actual capped finite window

The negative cap, the common finite window, and the oppositely oriented
positive cap give a smooth ambient two-chain with labelled horizontal
sides. Their full attaching paths cancel literally. The remaining end
chains are the complete cap-centre paths; they need not be constant.

This construction does not identify a Maslov index or assert a homotopy
between independently selected maps. Its inputs are the three retained
smooth maps, their actual labels, and their exact common seam readbacks.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Manifold Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped ContDiff Manifold Simplicial

namespace JainFirst.Pairwise.NativeContinuationEndpointChain

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

section Boundary

variable {Y : Type} [TopologicalSpace Y] (L : Bool → Set Y)

/-- The full end chain, together with its original two labelled endpoints. -/
def squareEndBoundary (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L false)
    (hUpper : ∀ s, F (s, 1) ∈ L true) (s : ChordInterval) :
    (polygonComplex (TopCat.of Y) L).X 1 :=
  inrX (labelledInclusion (TopCat.of Y) L) 1
      (simplexChain ((signedSquareEnd F s).comp orientedEdge)) +
    inlX (labelledInclusion (TopCat.of Y) L) 0 1 rfl
      (PolygonClass.side (X := TopCat.of Y) L false 0
          (simplexChain (ContinuousMap.const _ (signedSquareSide L false F 0 hLower s))) -
        PolygonClass.side (X := TopCat.of Y) L true 0
          (simplexChain (ContinuousMap.const _ (signedSquareSide L true F 1 hUpper s))))

/-- The native signed-square convention is right end minus left end,
including the labelled corner contributions. -/
theorem signedSquareClass_boundary_eq (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L false)
    (hUpper : ∀ s, F (s, 1) ∈ L true) :
    PolygonClass.boundary (X := TopCat.of Y) L
        (signedSquareClass L false true F hLower hUpper) =
      squareEndBoundary L F hLower hUpper 1 - squareEndBoundary L F hLower hUpper 0 := by
  rw [signedSquareClass_boundary]
  simp only [squareEndBoundary, map_sub]
  abel

/-- Equality of an entire seam also identifies its labelled corners.
No equality of boundary labels alone is used. -/
theorem squareEndBoundary_congr (F G : C(Square, Y))
    (hF₀ : ∀ s, F (s, 0) ∈ L false) (hF₁ : ∀ s, F (s, 1) ∈ L true)
    (hG₀ : ∀ s, G (s, 0) ∈ L false) (hG₁ : ∀ s, G (s, 1) ∈ L true)
    (s t : ChordInterval) (hFG : ∀ r, F (s, r) = G (t, r)) :
    squareEndBoundary L F hF₀ hF₁ s = squareEndBoundary L G hG₀ hG₁ t := by
  have hend : signedSquareEnd F s = signedSquareEnd G t :=
    ContinuousMap.ext hFG
  have hlo : signedSquareSide L false F 0 hF₀ s =
      signedSquareSide L false G 0 hG₀ t := Subtype.ext (hFG 0)
  have hhi : signedSquareSide L true F 1 hF₁ s =
      signedSquareSide L true G 1 hG₁ t := Subtype.ext (hFG 1)
  simp only [squareEndBoundary, hend, hlo, hhi]

/-- The two horizontal chains on their original distinct labels. -/
def squareSides (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L false)
    (hUpper : ∀ s, F (s, 1) ∈ L true) :
    (labelledChains (TopCat.of Y) L).X 1 :=
  PolygonClass.side (X := TopCat.of Y) L false 1
      (simplexChain ((signedSquareSide L false F 0 hLower).comp orientedEdge)) -
    PolygonClass.side (X := TopCat.of Y) L true 1
      (simplexChain ((signedSquareSide L true F 1 hUpper).comp orientedEdge))

end Boundary

section Smooth

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Restriction of the same globally smooth map to the closed unit square. -/
def smoothSquareRestriction (f : Point → M) (hf : ContMDiff 𝓘(ℝ, Point) I ∞ f) :
    C(Square, M) :=
  ⟨fun q ↦ f (q.1, q.2),
    hf.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩

variable (I) (L : Bool → Set M) in
/-- Three actual smooth pieces, with the positive cap carrying the reverse
orientation. Both seams retain the complete original paths. -/
structure SmoothCappedWindow where
  negative : Point → M
  window : Point → M
  positive : Point → M
  negative_smooth : ContMDiff 𝓘(ℝ, Point) I ∞ negative
  window_smooth : ContMDiff 𝓘(ℝ, Point) I ∞ window
  positive_smooth : ContMDiff 𝓘(ℝ, Point) I ∞ positive
  negative_lower : ∀ r, negative (r, 0) ∈ L false
  negative_upper : ∀ r, negative (r, 1) ∈ L true
  window_lower : ∀ r, window (r, 0) ∈ L false
  window_upper : ∀ r, window (r, 1) ∈ L true
  positive_lower : ∀ r, positive (r, 0) ∈ L false
  positive_upper : ∀ r, positive (r, 1) ∈ L true
  left_seam : ∀ t, negative (1, t) = window (0, t)
  right_seam : ∀ t, positive (1, t) = window (1, t)

namespace SmoothCappedWindow

variable {L : Bool → Set M} (C : SmoothCappedWindow I L)

def negativeSquare : C(Square, M) := smoothSquareRestriction C.negative C.negative_smooth
def windowSquare : C(Square, M) := smoothSquareRestriction C.window C.window_smooth
def positiveSquare : C(Square, M) := smoothSquareRestriction C.positive C.positive_smooth

/-- The literal sum of three smooth two-chains; the last cap is reversed. -/
def ambientChain :
    (SSet.chainComplex (smoothSingularSubcomplex I M : SSet) Zₘ).X 2 :=
  squareSmoothChain isOpen_univ (subset_univ _) C.negative_smooth.contMDiffOn +
    squareSmoothChain isOpen_univ (subset_univ _) C.window_smooth.contMDiffOn -
    squareSmoothChain isOpen_univ (subset_univ _) C.positive_smooth.contMDiffOn

/-- The same three pairs of original labelled sides, with the same signs. -/
def labelledSides : (labelledChains (TopCat.of M) L).X 1 :=
  squareSides L C.negativeSquare (fun s ↦ C.negative_lower s) (fun s ↦ C.negative_upper s) +
    squareSides L C.windowSquare (fun s ↦ C.window_lower s) (fun s ↦ C.window_upper s) -
    squareSides L C.positiveSquare (fun s ↦ C.positive_lower s) (fun s ↦ C.positive_upper s)

/-- The native integral relative class of the three retained pieces. -/
def polygonClass : PolygonClass (TopCat.of M) L :=
  signedSquareClass L false true C.negativeSquare
      (fun s ↦ C.negative_lower s) (fun s ↦ C.negative_upper s) +
    signedSquareClass L false true C.windowSquare
      (fun s ↦ C.window_lower s) (fun s ↦ C.window_upper s) -
    signedSquareClass L false true C.positiveSquare
      (fun s ↦ C.positive_lower s) (fun s ↦ C.positive_upper s)

omit [IsManifold I ∞ M] in
/-- This relative class is represented by the actual smooth ambient chain
and the literal labelled boundary chains, rather than a new abstract witness. -/
theorem polygonClass_eq_ofChains :
    C.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2 C.ambientChain) C.labelledSides := by
  have hminus := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    C.negative_smooth.contMDiffOn C.negativeSquare (fun _ ↦ rfl)
  have hwindow := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    C.window_smooth.contMDiffOn C.windowSquare (fun _ ↦ rfl)
  have hplus := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    C.positive_smooth.contMDiffOn C.positiveSquare (fun _ ↦ rfl)
  simp only [ambientChain, map_add, map_sub, hminus, hwindow, hplus]
  change _ = PolygonClass.ofChains (X := TopCat.of M) L
    ((simplexChain (C.negativeSquare.comp lowerTriangle) -
        simplexChain (C.negativeSquare.comp upperTriangle)) +
      (simplexChain (C.windowSquare.comp lowerTriangle) -
        simplexChain (C.windowSquare.comp upperTriangle)) -
      (simplexChain (C.positiveSquare.comp lowerTriangle) -
        simplexChain (C.positiveSquare.comp upperTriangle))) C.labelledSides
  simp only [polygonClass, signedSquareClass, labelledSides, squareSides,
    PolygonClass.ofChains, map_sub, map_add]
  abel

omit [IsManifold I ∞ M] in
/-- Both internal full-path seams cancel. The only remaining ends are the
positive and negative cap centres, with their original labelled corners. -/
theorem polygonClass_boundary :
    PolygonClass.boundary (X := TopCat.of M) L C.polygonClass =
      squareEndBoundary L C.positiveSquare
          (fun s ↦ C.positive_lower s) (fun s ↦ C.positive_upper s) 0 -
        squareEndBoundary L C.negativeSquare
          (fun s ↦ C.negative_lower s) (fun s ↦ C.negative_upper s) 0 := by
  have hm := squareEndBoundary_congr L C.negativeSquare C.windowSquare
    (fun s ↦ C.negative_lower s) (fun s ↦ C.negative_upper s)
    (fun s ↦ C.window_lower s) (fun s ↦ C.window_upper s) 1 0
    (fun t ↦ C.left_seam t)
  have hp := squareEndBoundary_congr L C.positiveSquare C.windowSquare
    (fun s ↦ C.positive_lower s) (fun s ↦ C.positive_upper s)
    (fun s ↦ C.window_lower s) (fun s ↦ C.window_upper s) 1 1
    (fun t ↦ C.right_seam t)
  rw [polygonClass, map_sub, map_add,
    signedSquareClass_boundary_eq, signedSquareClass_boundary_eq,
    signedSquareClass_boundary_eq, hm, hp]
  abel

end SmoothCappedWindow

end Smooth

end JainFirst.Pairwise.NativeContinuationEndpointChain
