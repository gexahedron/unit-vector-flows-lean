module

public import TauCeti.Algebra.Homology.SquareZero
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The subset model for the torus differential after changing coefficients -/

@[expose] public noncomputable section
open scoped Classical
namespace JainFirst.Floer

variable {ι R : Type} [CommRing R]

/-- In a split strip exactly one input factor can move from its upper chord.
The coefficient on that face is the corresponding two-hemisphere sum. -/
def splitTorusDifferential (c : ι → R) : Module.End R (Finset ι →₀ R) :=
  Finsupp.linearCombination R fun s => ∑ i ∈ s, Finsupp.single (s.erase i) (c i)

theorem splitTorusDifferential_zero : splitTorusDifferential (0 : ι → R) = 0 := by
  ext s
  simp [splitTorusDifferential]

/-- Coordinates on the homology of an actually zero differential. -/
def zeroDifferentialCoordinates {M : Type} [AddCommGroup M] [Module R M]
    (d : Module.End R M) (hd : d = 0) (hsq : d ∘ₗ d = 0) : d.homology hsq ≃ₗ[R] M := by
  subst d
  let d : Module.End R M := 0
  have hb : d.boundariesInKer = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx' := (LinearMap.mem_boundariesInKer d).mp hx
    have : (x : M) = 0 := by simpa [d] using hx'
    exact Subtype.ext this
  exact (d.boundariesInKer.quotEquivOfEqBot hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)

abbrev SplitTorusHF (ι R : Type) [CommRing R] :=
  (splitTorusDifferential (0 : ι → R)).homology (by simp [splitTorusDifferential_zero])

def splitTorusCoordinates : SplitTorusHF ι R ≃ₗ[R] (Finset ι →₀ R) :=
  zeroDifferentialCoordinates _ splitTorusDifferential_zero _

end JainFirst.Floer
