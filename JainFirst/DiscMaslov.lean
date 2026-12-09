module

public import JainFirst.DiscLocalHomology
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Disc
import TauCeti.AlgebraicTopology.Singular.Circle

public import JainFirst.DiscBoundaryWinding

/-! Compatibility wrapper retaining the original Maslov-dependent statement. -/
public noncomputable section
open AlgebraicTopology CategoryTheory Metric Set TauCeti TauCeti.HurewiczOne
open scoped unitInterval
namespace JainFirst
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- If the direction of a disc's boundary section reads as the determinant phase of a loop of
maximal totally real planes, relative winding computes the Maslov index of that loop. -/
theorem complexRelativeWinding_disk_eq_maslovIndex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : diskBoundaryPair.{0} 2 ⟶ complexPuncturedPair) (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (hphase : ∀ t : I,
      (puncturedComplexDirection (TopPair.Hom.snd u
        (sphereOneIsoCircleUnlifted.inv (Circle.expLoop t))) : ℂ) =
      hL₀.maslovPhase (Λ.isMaximalTotallyReal t)) :
    complexRelativeWinding (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      Λ.maslovIndex := by
  rw [complexRelativeWinding_disk]
  apply (Λ.maslovIndex_eq_degree hL₀ _ ?_).symm
  intro t
  rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply, ← Circle.expLoop_apply]
  exact hphase t

end JainFirst
