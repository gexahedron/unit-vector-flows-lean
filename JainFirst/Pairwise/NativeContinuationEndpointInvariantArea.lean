module

public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides
public import JainFirst.Pairwise.NativeContinuationEndpointActualChainArea
public import JainFirst.Pairwise.StripFamilyAreaClass

/-!
# Invariant area of the same capped continuation chain

The intrinsic side chains of the three retained physical pieces put their
native labelled class in the existing smooth-chain integration normal form.
Consequently the model-dependent invariant area character evaluates to the
integral of that very ambient chain, with the original negative/window/positive
signs. The two boundary models may differ and the full end paths may be
nonconstant. No class-comparison or cut-invariance hypothesis is introduced.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow

open Floer Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  {L₀ L₁ : Set M} {F H' : Fin 2 → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (H' j)]
  (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (nativeTwoLabels L₀ L₁ j)]
  [∀ j, IsManifold (I' j) ∞ (nativeTwoLabels L₀ L₁ j)]
  [∀ j, SigmaCompactSpace (nativeTwoLabels L₀ L₁ j)]
  (C : SmoothCappedWindow I (stripLabels L₀ L₁))
  (σ : SmoothTwoForm I M) (hclosed : mextDeriv σ.val = 0)
  (hL : ∀ j, IsSmoothEmbedding (I' j) I ∞
    (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
  (hVan : ∀ j, mpullback (I' j) I
    (Subtype.val : nativeTwoLabels L₀ L₁ j → M) σ.val = 0)

/-- The native invariant area of the actual relative class equals integration
over its literal smooth ambient chain. All six intrinsic sides are constructed. -/
theorem nativeClassAreaFamily_polygonClass_eq :
    nativeClassAreaFamily (I' := I') hclosed (fun j ↦ (hL j).contMDiff) hVan
        C.polygonClass =
      (integrationIntCochain σ.val).hom C.ambientChain := by
  change areaEvaluationFamily (nativeTwoLabels L₀ L₁) I' σ hclosed
    (fun j ↦ (hL j).contMDiff) hVan
    (nativeClassUnrelabel L₀ L₁ C.polygonClass) = _
  rw [C.nativeClassUnrelabel_polygonClass_eq_ofSmoothChains I' hL]
  exact areaEvaluationFamily_of_twoSmoothSides (nativeTwoLabels L₀ L₁) I'
    σ hclosed (fun j ↦ (hL j).contMDiff) hVan C.ambientChain
    (Fin.cases (C.lowerSmoothChain I' hL)
      (Fin.cases (-C.upperSmoothChain I' hL) fun i ↦ i.elim0))

/-- The same invariant character reads the three original physical square
integrals with precisely the signed orientation of the retained representative. -/
theorem nativeClassAreaFamily_polygonClass_eq_integrals :
    nativeClassAreaFamily (I' := I') hclosed (fun j ↦ (hL j).contMDiff) hVan
        C.polygonClass =
      (∫ z in unitSquare, planeAreaDensity σ.val C.negative z) +
        (∫ z in unitSquare, planeAreaDensity σ.val C.window z) -
        ∫ z in unitSquare, planeAreaDensity σ.val C.positive z := by
  rw [C.nativeClassAreaFamily_polygonClass_eq I' σ hclosed hL hVan]
  exact C.integrationIntCochain_ambientChain σ

/-- The invariant area differs from the original finite window only by the
two actual cap integrals, without identifying distinct exhausting cuts. -/
theorem nativeClassAreaFamily_polygonClass_sub_window :
    nativeClassAreaFamily (I' := I') hclosed (fun j ↦ (hL j).contMDiff) hVan
        C.polygonClass -
        (∫ z in unitSquare, planeAreaDensity σ.val C.window z) =
      (∫ z in unitSquare, planeAreaDensity σ.val C.negative z) -
        ∫ z in unitSquare, planeAreaDensity σ.val C.positive z := by
  rw [C.nativeClassAreaFamily_polygonClass_eq I' σ hclosed hL hVan]
  exact C.integrationIntCochain_ambientChain_sub_window σ

end JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow
