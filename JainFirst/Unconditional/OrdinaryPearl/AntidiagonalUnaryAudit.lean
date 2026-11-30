module

public import JainFirst.Unconditional.OrdinaryPearl.AntidiagonalUnaryRealization

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.AntidiagonalMorseDatum.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.AntidiagonalMorseDatum.height

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.AntidiagonalMorseDatum.selectedHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.AntidiagonalMorseDatum.selectedHeight

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.antidiagonalPairClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.antidiagonalPairClass

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryFamily

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnary_rigidIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnary_rigidIndex

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.AntidiagonalString.degree_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.AntidiagonalString.degree_ne

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.antidiagonalPureFibre_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.antidiagonalPureFibre_isEmpty

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.antidiagonalPositiveFibre_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.antidiagonalPositiveFibre_isEmpty

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryComplex_even_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryComplex_even_nonzero

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.AntidiagonalConfiguration.expectedDimension_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.AntidiagonalConfiguration.expectedDimension_odd

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryRealization

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryRealization_relClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryRealization_relClass

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryRealization_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.ordinaryAntidiagonalUnaryRealization_inr

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.antidiagonal_zeroDimensionalLocus_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.antidiagonal_zeroDimensionalLocus_isEmpty

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.height_pureConfiguration_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.height_pureConfiguration_nonempty

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.height_pureConfiguration_expectedDimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.height_pureConfiguration_expectedDimension

/-- info: 'JainFirst.Unconditional.OrdinaryPearl.emptyAntidiagonalFamily_rigidIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryPearl.emptyAntidiagonalFamily_rigidIndex

namespace JainFirst.Unconditional.OrdinaryPearl

set_option autoImplicit false

open TauCeti JainFirst.Floer JainFirst.PaperFaithful.Pearl

/-- The literal family and its index theorem fill the exact antidiagonal slots of
`Pearl.OrdinaryLocalPSSAcceptance` and of the reduced retraction premise. -/
example (m : ℕ) (J : SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere))
    (M : AntidiagonalMorseDatum) :
    ∃ (TE : Fin m → MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass),
      ∀ e, AntidiagonalUnaryRigidIndex (TE e) :=
  ⟨fun _ ↦ ordinaryAntidiagonalUnaryFamily J M, fun _ ↦ ordinaryAntidiagonalUnary_rigidIndex J M⟩

end JainFirst.Unconditional.OrdinaryPearl
