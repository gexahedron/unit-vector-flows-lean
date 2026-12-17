module

public import JainFirst.Floer.IntersectionAlgebra

/-!
# Application of the localized mirror comparison

The comparison relates both parities of morphism cohomology to finite free
matrix factorizations over the critical completion.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

namespace JainFirst.Floer

variable {k : Type} [Field k] [CharP k 2] {ι : Type} [Fintype ι]
  {O : Type} {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q)
  (q : ι → k)

local notation "W" roots =>
  (algebraMap (EquatorJacobian.Laurent ι k) (EquatorJacobian.Completion roots)
    (EquatorJacobian.laurentPotential q))

/-- A completed mirror comparison on the original cochain category. This is the
conclusion of the Smith comparison and split-generation in §3.2. The original
objects have finite free matrix-factorization representatives. -/
def HasCompletedMirrorComparison : Prop :=
  ∃ (roots : ι → kˣ) (_ : ∀ i, (roots i : k) ^ 2 = q i)
    (L : O → TauCeti.MatrixFactorization (EquatorJacobian.Completion roots) (W roots)),
    Nonempty (∀ X Y p, (C.cohomologyGrading X Y).piece p ≃ₗ[k]
      periodicHomologyOver k (L X) (L Y) p)

section SplitGenerator

variable {D E : Type*}
  [Category.{0} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [Category.{0} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in
/-- The completed comparison in §3.2 follows from the exact extension, its
identifications with the original Hom comparisons, and split-generation
by the Clifford torus on which the comparison is already bijective. -/
theorem hasCompletedMirrorComparison_of_splitGenerator
    (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)
    (cliffordTorus : O) (inc : O → D) (F : D ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
    (L : O → TauCeti.MatrixFactorization (EquatorJacobian.Completion roots) (W roots))
    (compare : ∀ X Y p, (C.cohomologyGrading X Y).piece p →ₗ[k]
      periodicHomologyOver k (L X) (L Y) p)
    (sourceShift : ∀ X Y (n : ℤ), (C.cohomologyGrading X Y).piece (n : ZMod 2) ≃
      (inc X ⟶ (inc Y)⟦n⟧))
    (targetShift : ∀ X Y (n : ℤ), periodicHomologyOver k (L X) (L Y) (n : ZMod 2) ≃
      (F.obj (inc X) ⟶ F.obj ((inc Y)⟦n⟧)))
    (hComm : ∀ X Y (n : ℤ) x,
      F.map (sourceShift X Y n x) = targetShift X Y n (compare X Y (n : ZMod 2) x))
    (hA : (ObjectProperty.singleton (inc cliffordTorus)).IsClassicalTriangulatedGenerator)
    (hGen : ∀ p, Function.Bijective (compare cliffordTorus cliffordTorus p)) :
    HasCompletedMirrorComparison C q :=
  ⟨roots, hroot, L, ⟨homologyComparison_of_splitGenerator C cliffordTorus inc F L compare
    sourceShift targetShift hComm hA hGen⟩⟩

end SplitGenerator

/-- A completed comparison transports nonvanishing to a mixed cohomology group,
using matrix-factorization nonorthogonality over the regular local completion. -/
theorem mixedCohomology_of_completedMirror
    (h : HasCompletedMirrorComparison C q) (P Q' : O)
    (hP : Nontrivial (C.HomCohomology P P)) (hQ : Nontrivial (C.HomCohomology Q' Q')) :
    Nontrivial (C.HomCohomology P Q') := by
  obtain ⟨roots, _, L, ⟨e⟩⟩ := h
  exact nontrivial_floer_of_equatorComparison C roots q L e P Q' hP hQ

end JainFirst.Floer
