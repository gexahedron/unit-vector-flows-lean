module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredNativeDegree
public import JainFirst.NativeInterface.V2.StripSpaces
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! Compare the original two typed weighted states using the exact
integer indices of their normalized models and the restored native
relative loop. Keeping the model reduction separate avoids confusing
the original weight with a zero-weight deformation. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped unitInterval ENNReal

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Native.StripAnalysis NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

variable {E V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Finish the original weighted difference after each genuinely
computed model index. The output is the degree of the original raw
native class loop rather than the analytic measured auxiliary loop. -/
theorem selectedOrderedEnds_originalWeightedIndex_difference
    (δ : ℝ) (P₀ P₁ : Bool → ℝ → Submodule ℝ E)
    (L₀ : StripW1p δ P₀ 4 →L[ℝ] StripLp (E := E) 4)
    (L₁ : StripW1p δ P₁ 4 →L[ℝ] StripLp (E := E) 4)
    {i₀ i₁ : ℤ} (hReduction₀ : L₀.index = i₀) (hReduction₁ : L₁.index = i₁)
    {R : Submodule ℝ V} {B : Submodule ℝ W} (hR : IsComplexRealForm R) (hB : IsComplexRealForm B)
    (e₀ e₁ : E ≃L[ℝ] V) (a b : V ≃L[ℂ] W)
    (A₀ A₁ : Bool → ChordInterval → V ≃L[ℂ] V)
    (hA₀ : ∀ j s, R.map ((A₀ j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P₀ j s).map e₀.toLinearMap)
    (hA₁ : ∀ j s, R.map ((A₁ j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P₁ j s).map e₁.toLinearMap)
    (analytic native : Path (1 : Circle) 1)
    (hIndex : i₀ - i₁ = Circle.degree analytic)
    (hAnalytic : ∀ t, analytic t = relativeComplexFramePhase A₀ A₁ t)
    (hNative : ∀ (s : ℝ) (F G : Bool → W ≃L[ℂ] W),
      (∀ j, B.map ((F j).toLinearMap.restrictScalars ℝ) =
        (P₀ j s).map (e₀.trans (measuredReadoutRealEquiv a)).toLinearMap) →
      (∀ j, B.map ((G j).toLinearMap.restrictScalars ℝ) =
        (P₁ j s).map (e₁.trans (measuredReadoutRealEquiv b)).toLinearMap) →
      native (stripParameter s) =
        relativeComplexFramePhase (fun j _ ↦ F j) (fun j _ ↦ G j) (stripParameter s)) :
    L₀.index - L₁.index = Circle.degree native := by
  have hNativeDeg : Circle.degree analytic = Circle.degree native :=
    actualMeasuredRawTrace_loop_degree_eq hR hB a b e₀ e₁ P₀ P₁
      A₀ A₁ hA₀ hA₁ analytic native hAnalytic hNative
  rw [hReduction₀,hReduction₁]
  exact hIndex.trans hNativeDeg

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedOrderedEnds_originalWeightedIndex_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedOrderedEnds_originalWeightedIndex_difference

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
