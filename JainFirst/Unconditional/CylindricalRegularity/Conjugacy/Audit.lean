module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main

/-!
# Audit of package X5 (`SelectionConjugacy`)

Enforced three-axiom guards on the closing theorem, its instance, the generic chart-independence
theorem and the main lemmas of the chain C1–C4, and an `example` showing that the frozen statement of
`Interfaces.lean` is proved with no further hypothesis.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

/-- The frozen statement, with no further hypothesis. -/
example : SelectionConjugacy G φ edge hRef upper hUpper hR W :=
  selectionConjugacy G φ edge hRef upper hUpper hR W

/-- The cross package needs only its realized-chart part. -/
example (hA : CrossActualRegularity G φ edge hRef upper hUpper hR W) :
    CrossRegularity G φ edge hRef upper hUpper hR W :=
  crossRegularity_of_crossActual G φ edge hRef upper hUpper hR W hA

end JainFirst.Unconditional.CylindricalRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.selectionConjugacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.selectionConjugacy

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.levelRegular_of_actualStripStateRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.levelRegular_of_actualStripStateRegular

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.surjective_linearization_of_actualStripStateRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.surjective_linearization_of_actualStripStateRegular

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.RealTube.fderiv_sectionMap_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.RealTube.fderiv_sectionMap_ae

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.RealTube.frame_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.RealTube.frame_symm_apply

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.hasFDerivAt_selection_centreSymbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.hasFDerivAt_selection_centreSymbol

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.tubeResidual_derivative_conjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.tubeResidual_derivative_conjugate

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.fderiv_ae_of_core_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.fderiv_ae_of_core_formula

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Conjugacy.surjective_of_denseSpan_intertwining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Conjugacy.surjective_of_denseSpan_intertwining

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.allStripRegularity_of_actualSubpackages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.allStripRegularity_of_actualSubpackages

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.crossRegularity_of_crossActual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.crossRegularity_of_crossActual

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.stationaryRegularity_of_stationaryActual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.stationaryRegularity_of_stationaryActual
