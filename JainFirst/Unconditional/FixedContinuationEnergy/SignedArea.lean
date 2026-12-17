module

public import JainFirst.Unconditional.FixedContinuationEnergy.SignedClass
public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily
import all JainFirst.Floer.SimplexEdgeCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSmooth
import all JainFirst.Floer.SignedSquareClassCore

/-! Evaluate a signed square with arbitrary full end paths. The two
horizontal edges are read in their own embedded manifolds. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open PolygonClass Extraction.EnergyArea Pairwise.NativeContinuationEndpointChain

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  (L : O → Set M) {F H' : O → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (H' j)] (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold (I' j) ∞ (L j)]

theorem area_signed (σ : SmoothTwoForm I M)
    (hclosed : mextDeriv σ.val = 0)
    (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) σ.val = 0)
    (a b : O) (f : Point → M) (hf : ContMDiff 𝓘(ℝ, Point) I ∞ f)
    (h₀ : ∀ r : ℝ, f (r,0) ∈ L a) (h₁ : ∀ r : ℝ, f (r,1) ∈ L b) :
    areaEvaluationFamily L I' σ hclosed (fun j ↦ (hL j).contMDiff) hVan
      (signedSquareClass L a b (smoothSquareRestriction f hf)
        (fun s ↦ h₀ s) (fun s ↦ h₁ s)) =
      ∫ z in unitSquare, planeAreaDensity σ.val f z := by
  let e₀ := smoothSquareSideChain (hL a) f hf 0 h₀
  let e₁ := smoothSquareSideChain (hL b) f hf 1 h₁
  have hb := smoothChainInclusion_smoothSquareSideChain (L := L) (a := a) (hL a) f hf 0 h₀
  have ht := smoothChainInclusion_smoothSquareSideChain (L := L) (a := b) (hL b) f hf 1 h₁
  have hc := smoothChainInclusion_squareSmoothChain isOpen_univ (subset_univ _)
    hf.contMDiffOn (smoothSquareRestriction f hf) (fun _ ↦ rfl)
  change _ = Floer.simplexChain ((smoothSquareRestriction f hf).comp lowerTriangle) -
    Floer.simplexChain ((smoothSquareRestriction f hf).comp upperTriangle) at hc
  have hrep : signedSquareClass L a b (smoothSquareRestriction f hf)
      (fun s ↦ h₀ s) (fun s ↦ h₁ s) = ofChains (X := TopCat.of M) L
      ((smoothChainInclusion (N := M) I).f 2
        (squareSmoothChain isOpen_univ (subset_univ _) hf.contMDiffOn))
      (side (X := TopCat.of M) L a 1
          ((smoothChainInclusion (N := L a) (I' a)).f 1 e₀) +
        side (X := TopCat.of M) L b 1
          ((smoothChainInclusion (N := L b) (I' b)).f 1 (-e₁))) := by
    unfold e₀ e₁
    rw [signedSquareClass,hc,map_neg,map_neg,hb,ht,sub_eq_add_neg,sub_eq_add_neg]
  rw [hrep, ← integrationIntCochain_squareSmoothChain isOpen_univ (subset_univ _) hf.contMDiffOn σ]
  have hsplit : ∀ c l l', ofChains (X := TopCat.of M) L c (l + l') =
      (ofChains (X := TopCat.of M) L c 0 + ofChains (X := TopCat.of M) L 0 l) +
        ofChains (X := TopCat.of M) L 0 l' := by
    intro c l l'
    rw [← ofChains_add, ← ofChains_add]
    simp
  rw [hsplit, map_add, map_add, areaEvaluationFamily_ambient L I' σ hclosed _ hVan,
    areaEvaluationFamily_side L I' σ hclosed _ hVan a e₀,
    areaEvaluationFamily_side L I' σ hclosed _ hVan b (-e₁), add_zero, add_zero]

end JainFirst.Unconditional.FixedContinuationEnergy
