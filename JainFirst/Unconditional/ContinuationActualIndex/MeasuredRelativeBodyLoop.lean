module

public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex

/-! Retain the actual analytic frames on a pair of selected constant
bodies with the same physical ordered ends, which may have different
unitary coordinate readouts. This exposes the checked relative integer
before its phase is identified with the collared geometry. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Matrix Set TauCeti
open scoped unitInterval ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3500000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "UGroup" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "face" d => ite (d = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The two same-ended original normalized state operators have the
relative analytic degree on their own continuous closed-width
boundary-frame readbacks; the common endpoint is compared in the
original two physical coordinate realizations. -/
theorem exists_measuredRelativeBodyLoop_of_orderedEndUnitary {n : ℕ}
    (Ω₀ Ω₁ : SymplecticForm (H (n + 1)))
    (hΩ₀ : ∀ x y, (inner ℂ x y).im = Ω₀ x y)
    (hΩ₁ : ∀ x y, (inner ℂ x y).im = Ω₁ x y)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule (H (n+1))))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule (H (n+1))))
    {P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n+1))}
    {Q₀ Q₁ : Bool → Bool → Submodule ℝ (H (n+1))}
    (M₀ : StripEuclideanEndModel Ω₀ 0 P₀ Q₀) (M₁ : StripEuclideanEndModel Ω₁ 0 P₁ Q₁)
    (hQLag₀ : ∀ d b, Ω₀.IsLagrangian (Q₀ d b))
    (hQLag₁ : ∀ d b, Ω₁.IsLagrangian (Q₁ d b))
    (hTrans : ∀ d, Disjoint (Q₁ d false) (Q₁ d true))
    (V : Bool → UGroup (n+1))
    (hV : ∀ d b, (Q₀ d b).map
      ((UnitaryGroup.toLinearIsometryEquiv (V d)).toLinearEquiv.restrictScalars ℝ).toLinearMap = Q₁ d b)
    {ε : ℝ} (hε : 0 < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) η (fun b _ ↦ Q₁ d b) 4).IsInvertible) :
    ∃ (E₀ E₁ : Bool → I → H (n+1) ≃L[ℂ] H (n+1)) (Γ : Path (1 : Circle) 1),
      (∀ b, Continuous fun t ↦ (E₀ b t : H (n+1) →L[ℂ] H (n+1))) ∧
      (∀ b, Continuous fun t ↦ (E₁ b t : H (n+1) →L[ℂ] H (n+1))) ∧
      (∀ b s, (realSubspace (Fin (n+1))).map
        ((E₀ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P₀ b s) ∧
      (∀ b s, (realSubspace (Fin (n+1))).map
        ((E₁ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P₁ b s) ∧
      (∀ d b, (realSubspace (Fin (n+1))).map
        ((E₀ b (face d)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Q₀ d b) ∧
      (∀ d b, (realSubspace (Fin (n+1))).map
        ((E₁ b (face d)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Q₁ d b) ∧
      (∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) ∧
      (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 P₀ 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 P₁ 4).index = Circle.degree Γ := by
  obtain ⟨A₀,A₁,F₀,F₁,W₀,W₁,_,R₀,_,_,γ,_,_,_,hA₀,hA₁,hIA₀,hIA₁,hAJ₀,hAJ₁,
    hUniform₀,hUniform₁,_,_,hF₀,hF₁,hFP₀,hFP₁,hW₀,hW₁,hTail₀,hTail₁,_,_,hγ,hIndex⟩ :=
    exists_index_difference_stripEuclidean_of_unitary_endComparison Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁
      P₀ P₁ Q₀ Q₁ M₀.lagrangian M₁.lagrangian hQLag₀ hQLag₁ M₀.smoothProjection M₁.smoothProjection
      hTrans M₀.rate_pos M₁.rate_pos M₀.decay M₁.decay V hV le_rfl hε hInv M₀.fredholm M₁.fredholm
  obtain ⟨E₀,E₁,Γ,hE₀,hE₁,hEP₀,hEP₁,hLeft₀,hRight₀,hLeft₁,hRight₁,hΓ,hDegree⟩ :=
    exists_unfrozen_stripRelativeLoop P₀ P₁ A₀ A₁ hA₀.continuous hA₁.continuous hIA₀ hIA₁
      hAJ₀ hAJ₁ M₀.rate_pos M₁.rate_pos hUniform₀ hUniform₁ F₀ F₁
      (fun j ↦ continuous_induced_rng.2 (hF₀ j).continuous)
      (fun j ↦ continuous_induced_rng.2 (hF₁ j).continuous) hFP₀ hFP₁ W₀ W₁ R₀ hTail₀ hTail₁ γ hγ
  have hEnd {Q : Bool → Bool → Submodule ℝ (H (n+1))}
      (E : Bool → I → H (n+1) ≃L[ℂ] H (n+1)) (W : Bool → Bool → UGroup (n+1))
      (hLeft : ∀ b, E b 0 = stripUnitaryComplexFrame (W b false))
      (hRight : ∀ b, E b 1 = stripUnitaryComplexFrame (W b true))
      (hW : ∀ b d, (W b d : Mat (n+1)).realImage = Q d b)
      (d b : Bool) :
      (realSubspace (Fin (n+1))).map
        ((E b (face d)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Q d b := by
    cases d
    · change (realSubspace (Fin (n+1))).map
        ((E b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Q false b
      rw [hLeft]
      exact (realSubspace_map_stripUnitaryComplexFrame (W b false)).trans (hW b false)
    · change (realSubspace (Fin (n+1))).map
        ((E b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Q true b
      rw [hRight]
      exact (realSubspace_map_stripUnitaryComplexFrame (W b true)).trans (hW b true)
  exact ⟨E₀,E₁,Γ,hE₀,hE₁,hEP₀,hEP₁,hEnd E₀ W₀ hLeft₀ hRight₀ hW₀,
    hEnd E₁ W₁ hLeft₁ hRight₁ hW₁,hΓ,hIndex.trans hDegree⟩

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_measuredRelativeBodyLoop_of_orderedEndUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.exists_measuredRelativeBodyLoop_of_orderedEndUnitary

