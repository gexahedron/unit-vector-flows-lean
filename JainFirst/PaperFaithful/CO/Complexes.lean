module

public import JainFirst.PaperFaithful.CO.Counted
public import JainFirst.FloerTensor
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.ParityHochschild
import all JainFirst.HochschildBarGrading
import all JainFirst.HochschildBarClosedOpen
import all JainFirst.FloerTensor

/-!
# Identification with the integrated Hochschild and Hom complexes

AD08 (adaptation): the exposed complex used to define the count is the integrated
parity Hochschild complex, by equality of complexes. Likewise the length-zero target
is the actual category Hom complex. There is no independent Hochschild theory or
freely chosen comparison of cohomology vector spaces in these definitions.
-/

public noncomputable section

open CategoryTheory TauCeti JainFirst.HochschildBar
open scoped ContDiff Manifold TensorProduct

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false

private theorem countedComplex_eq_proof {R B : Type} [CommRing R] [CharP R 2]
    [AddCommGroup B] [Module R B] (Δ : B →ₗ[R] B ⊗[R] B)
    (G : InternalGrading R B (ZMod 2)) (b : ParityHochschild.cochains Δ G (2 : ZMod 2))
    (hb : b.val ∘ₗ b.val = 0) : countedComplex Δ G b hb = ParityHochschild.complex b hb :=
  rfl

/-- AD08, adaptation: the exposed count complex equals the integrated parity complex. -/
theorem countedComplex_eq {R B : Type} [CommRing R] [CharP R 2]
    [AddCommGroup B] [Module R B] (Δ : B →ₗ[R] B ⊗[R] B)
    (G : InternalGrading R B (ZMod 2)) (b : ParityHochschild.cochains Δ G (2 : ZMod 2))
    (hb : b.val ∘ₗ b.val = 0) : countedComplex Δ G b hb = ParityHochschild.complex b hb :=
  countedComplex_eq_proof Δ G b hb

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Floer.FloerGeometry (form := form) L) {R : Type} [CommRing R] [CharP R 2]
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree)) (T : O)

private theorem restrictedComplex_eq_proof :
    restrictedComplex D C T = hochschildComplex C.toCurvedAInfinityCategory T := rfl

/-- AD08, adaptation: the actual count target is precisely the existing Hochschild complex. -/
theorem restrictedComplex_eq_hochschildComplex :
    restrictedComplex D C T = hochschildComplex C.toCurvedAInfinityCategory T :=
  restrictedComplex_eq_proof D C T

private theorem endComplex_eq_proof : endComplex C T = C.homComplex T T := rfl

/-- AD08, adaptation: the existing nullary target is the actual source Hom complex. -/
theorem endComplex_eq_homComplex : endComplex C T = C.homComplex T T :=
  endComplex_eq_proof D C T

end JainFirst.PaperFaithful.CO
