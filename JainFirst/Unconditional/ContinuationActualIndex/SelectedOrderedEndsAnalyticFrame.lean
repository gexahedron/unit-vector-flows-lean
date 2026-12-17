module
public import JainFirst.Unconditional.ContinuationActualIndex.MeasuredRelativeBodyLoop
public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds
public import JainFirst.Floer.StripParameterInverse

/-! The analytic relative loop has the *actual* closed-width normalized
trace planes up to the two selected transverse ends, for the precise
real zero-model pair obtained from the original weighted operators. -/

@[expose] public noncomputable section

open Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped unitInterval ENNReal RealInnerProductSpace

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n : ℕ}
local notation "H" => EuclideanSpace ℂ (Fin (n+1))
local notation "RealH" => realSubspace (Fin (n+1))
local notation "endFace" b:max => ite (b = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- A compactified analytic trace that reads the finite and both
infinite selected Lagrangian planes is itself Lagrangian everywhere. -/
theorem orderedEnd_compactTrace_lagrangian
    (Ω : SymplecticForm H) (A : Bool → ChordInterval → H ≃L[ℂ] H)
    (P : Bool → ℝ → Submodule ℝ H) (Q : Bool → Bool → Submodule ℝ H)
    (hP : ∀ b s, Ω.IsLagrangian (P b s)) (hQ : ∀ d b, Ω.IsLagrangian (Q d b))
    (hA : ∀ b s, (RealH).map ((A b (stripParameter s)).toLinearMap.restrictScalars ℝ) = P b s)
    (hEnd : ∀ d b, (RealH).map ((A b (endFace d)).toLinearMap.restrictScalars ℝ) = Q d b) :
    ∀ b t, Ω.IsLagrangian ((RealH).map ((A b t).toLinearMap.restrictScalars ℝ)) := by
  intro b t
  by_cases hl : t = chordStart
  · rw [hl,show chordStart = endFace false from rfl,hEnd]
    exact hQ false b
  by_cases hr : t = chordFinish
  · rw [hr,show chordFinish = endFace true from rfl,hEnd]
    exact hQ true b
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne t.property.1 (fun h ↦ hl (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h ↦ hr (Subtype.ext h))⟩
  rw [← V4.stripParameter_finiteStripParameter t ht,hA]
  exact hP b (V4.finiteStripParameter t)

/-- The exact degree loop also retains all trace witnesses needed
to remove the original physical splice. No extra structural assumption
on the bodies is required. -/
theorem exists_selectedOrderedEnds_analyticFrameLoop
    (Ω₀ Ω₁ : SymplecticForm H)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule H))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule H))
    (hΩ₀ : ∀ x y, (inner ℂ x y).im = Ω₀ x y)
    (hΩ₁ : ∀ x y, (inner ℂ x y).im = Ω₁ x y)
    {N₀ N₁ : Bool → ℝ → Submodule ℝ H}
    {Q₀ Q₁ : Bool → Bool → Submodule ℝ H}
    (T₀ : StripEuclideanEndModel Ω₀ 0 N₀ Q₀)
    (T₁ : StripEuclideanEndModel Ω₁ 0 N₁ Q₁)
    (hQLag₀ : ∀ d b, Ω₀.IsLagrangian (Q₀ d b)) (hQLag₁ : ∀ d b, Ω₁.IsLagrangian (Q₁ d b))
    (hTrans : ∀ d, Disjoint (Q₁ d false) (Q₁ d true))
    (V : Bool → Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hV : ∀ d b, (Q₀ d b).map
      ((UnitaryGroup.toLinearIsometryEquiv (V d)).toLinearEquiv.restrictScalars ℝ).toLinearMap = Q₁ d b) :
    ∃ (A₀ A₁ : Bool → ChordInterval → H ≃L[ℂ] H) (Γ : Path (1 : Circle) 1),
      (∀ b, Continuous fun t ↦ (A₀ b t : H →L[ℂ] H)) ∧
      (∀ b, Continuous fun t ↦ (A₁ b t : H →L[ℂ] H)) ∧
      (∀ b s, (RealH).map ((A₀ b (stripParameter s)).toLinearMap.restrictScalars ℝ) = N₀ b s) ∧
      (∀ b s, (RealH).map ((A₁ b (stripParameter s)).toLinearMap.restrictScalars ℝ) = N₁ b s) ∧
      (∀ b t, Ω₀.IsLagrangian ((RealH).map ((A₀ b t).toLinearMap.restrictScalars ℝ))) ∧
      (∀ b t, Ω₁.IsLagrangian ((RealH).map ((A₁ b t).toLinearMap.restrictScalars ℝ))) ∧
      (∀ d b, ((RealH).map ((A₀ b (endFace d)).toLinearMap.restrictScalars ℝ)).map
        ((stripUnitaryComplexFrame (V d)).toLinearMap.restrictScalars ℝ) =
        (RealH).map ((A₁ b (endFace d)).toLinearMap.restrictScalars ℝ)) ∧
      (∀ t, Γ t = relativeComplexFramePhase A₀ A₁ t) ∧
      (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 N₀ 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 N₁ 4).index = Circle.degree Γ := by
  obtain ⟨ε,hε,hInv⟩ := exists_mixedStageCobordismRelativeEndpointPlaneGap Ω₁ hComp₁ Q₁ hQLag₁ hTrans
  obtain ⟨A₀,A₁,Γ,hA₀,hA₁,hB₀,hB₁,hEnd₀,hEnd₁,hΓ,hIndex⟩ :=
    exists_measuredRelativeBodyLoop_of_orderedEndUnitary Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁
      T₀ T₁ hQLag₀ hQLag₁ hTrans V hV hε hInv
  have hLag₀ := orderedEnd_compactTrace_lagrangian Ω₀ A₀ N₀ Q₀ T₀.lagrangian hQLag₀ hB₀ hEnd₀
  have hLag₁ := orderedEnd_compactTrace_lagrangian Ω₁ A₁ N₁ Q₁ T₁.lagrangian hQLag₁ hB₁ hEnd₁
  refine ⟨A₀,A₁,Γ,hA₀,hA₁,hB₀,hB₁,hLag₀,hLag₁,?_,hΓ,hIndex⟩
  intro d j
  rw [hEnd₀,hEnd₁]
  exact hV d j

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.orderedEnd_compactTrace_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orderedEnd_compactTrace_lagrangian

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selectedOrderedEnds_analyticFrameLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_selectedOrderedEnds_analyticFrameLoop

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
