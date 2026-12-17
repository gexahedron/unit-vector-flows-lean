module

public import JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase
public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryWinding
public import JainFirst.Native.StripAnalysis.StripEuclideanConjugateEndIndex

/-!
# The relative integer of the measured round strip operators

The measured Euclidean end models give the already established analytic
relative index. After removing the analytic freezing gauge, their genuine
moving-plane loop is matched to the native determinant loop by the two
independent model identifications. Nothing here assumes the wanted index
difference or a degree equality.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Matrix Set TauCeti
open scoped unitInterval ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Pairwise

open Floer Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 110000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "UGroup" n:max => Matrix.unitaryGroup (Fin n) ℂ

local instance mixedStageCobordismRelativeMeasuredIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Relative index on two genuinely measured round moving-boundary models.
The exact native readout only says which four tangent-plane phases are being
measured; the analytic index identity is derived separately. -/
theorem mixedStageCobordismRelativeMeasuredIndex_eq_nativeDegree {n : ℕ}
    (Ω₀ Ω₁ : SymplecticForm (H (n + 1)))
    (hΩ₀ : ∀ x y, (inner ℂ x y).im = Ω₀ x y) (hΩ₁ : ∀ x y, (inner ℂ x y).im = Ω₁ x y)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    {P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n + 1))}
    {Q₀ Q₁ : Bool → Bool → Submodule ℝ (H (n + 1))} {δ ε : ℝ}
    (M₀ : StripEuclideanEndModel Ω₀ δ P₀ Q₀) (M₁ : StripEuclideanEndModel Ω₁ δ P₁ Q₁)
    (hQLag₀ : ∀ d j, Ω₀.IsLagrangian (Q₀ d j)) (hQLag₁ : ∀ d j, Ω₁.IsLagrangian (Q₁ d j))
    (hTrans : ∀ d, Disjoint (Q₁ d false) (Q₁ d true))
    (V : Bool → UGroup (n + 1))
    (hV : ∀ d j, (Q₀ d j).map
      ((UnitaryGroup.toLinearIsometryEquiv (V d)).toLinearEquiv.restrictScalars ℝ).toLinearMap = Q₁ d j)
    (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun j _ ↦ Q₁ d j) 4).IsInvertible)
    {R : Submodule ℝ W} (hR : IsComplexRealForm R)
    (a b : H (n + 1) ≃L[ℂ] W) (native : Path (1 : Circle) 1)
    (hNative : ∀ (s : ℝ) (E F : Bool → W ≃L[ℂ] W),
      (∀ j, R.map ((E j).toLinearMap.restrictScalars ℝ) =
        (P₀ j s).map (a.toLinearMap.restrictScalars ℝ)) →
      (∀ j, R.map ((F j).toLinearMap.restrictScalars ℝ) =
        (P₁ j s).map (b.toLinearMap.restrictScalars ℝ)) →
      native (stripParameter s) =
        relativeComplexFramePhase (fun j _ ↦ E j) (fun j _ ↦ F j) (stripParameter s)) :
    (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index =
      Circle.degree native := by
  obtain ⟨A₀,A₁,F₀,F₁,W₀,W₁,_,R₀,_,_,γ,_,_,_,hA₀,hA₁,hIA₀,hIA₁,hAJ₀,hAJ₁,
    hUniform₀,hUniform₁,_,_,hF₀,hF₁,hFP₀,hFP₁,_,_,hTail₀,hTail₁,_,_,hγ,hIndex⟩ :=
    exists_index_difference_stripEuclidean_of_unitary_endComparison Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁
      P₀ P₁ Q₀ Q₁ M₀.lagrangian M₁.lagrangian hQLag₀ hQLag₁ M₀.smoothProjection M₁.smoothProjection
      hTrans M₀.rate_pos M₁.rate_pos M₀.decay M₁.decay V hV hδ hδε hInv M₀.fredholm M₁.fredholm
  obtain ⟨E₀,E₁,Γ,_,_,hEP₀,hEP₁,_,_,_,_,hΓ,hDegree⟩ :=
    exists_unfrozen_stripRelativeLoop P₀ P₁ A₀ A₁ hA₀.continuous hA₁.continuous hIA₀ hIA₁
      hAJ₀ hAJ₁ M₀.rate_pos M₁.rate_pos hUniform₀ hUniform₁ F₀ F₁
      (fun j ↦ continuous_induced_rng.2 (hF₀ j).continuous)
      (fun j ↦ continuous_induced_rng.2 (hF₁ j).continuous) hFP₀ hFP₁ W₀ W₁ R₀ hTail₀ hTail₁ γ hγ
  exact hIndex.trans (hDegree.trans
    (mixedStageCobordismRelativeDegree_eq_of_measuredReadouts
      isMaximalTotallyReal_realSubspace hR a b P₀ P₁ E₀ E₁ hEP₀ hEP₁ Γ native hΓ hNative))

end JainFirst.Pairwise
