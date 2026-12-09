module

public import JainFirst.Unconditional.CylindricalEndData.Boundary.Main

/-!
# Audit of `JainFirst/Unconditional/CylindricalEndData/Boundary` (agent `fbs`)

Enforced axiom checks for every public theorem of `Diffeomorph.lean`, `Structures.lean`, `FalseSeed.lean` and
`Main.lean`; examples showing that each statement of `Interfaces.lean` holds with no further hypothesis, and three
examples with content at the manuscript's structures: every member of an end family has the manuscript's boundary
slices (`J₀` at time `0`; `J₀` at time `1` at false indices, `Φ_* J₀` at true indices); at a false index every member
is the `J₀`-centred Cayley image of the relative Hilbert coefficient alone (no base term); the actual outgoing map is
a diffeomorphism whose inverse is the explicit `nativeTraceEdgeEndHomeomorphInv`.
-/

namespace JainFirst.Unconditional.CylindricalEndData.Boundary.Audit

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.Unconditional.OrdinaryStage
  JainFirst.Native.Slice.Block.F3
open scoped ContDiff Manifold

/-! ## The statements of `Interfaces.lean`, with no further hypothesis -/

example {E : Type} [Fintype E] [DecidableEq E] : EndMapInverseSmooth E := endMapInverseSmooth E

example {E : Type} [Fintype E] [DecidableEq E] : EndMapDiffeomorph E := endMapDiffeomorph E

example {E : Type} [Fintype E] [DecidableEq E] : BoundaryCompatible E := boundaryCompatible E

example {E : Type} [Fintype E] [DecidableEq E] : FalseSeedRound E := falseSeedRound E

example {E : Type} [Fintype E] [DecidableEq E] : FalseBaseCoefficientZero E := falseBaseCoefficientZero E

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] : FalseEndGenericAxes V E :=
  falseEndGenericAxes V E

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] : ManuscriptEndPerturbations V E :=
  manuscriptEndPerturbations V E

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] : ManuscriptSmallCollarEndFamilies V E :=
  manuscriptSmallCollarEndFamilies V E

/-! ## Examples with content -/

/-- The actual outgoing map is a smooth diffeomorphism with the explicit inverse. -/
example {E : Type} [Fintype E] [DecidableEq E] {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (x : Dart E → UnitSphere) :
    nativeTraceEdgeEndHomeomorphInv hR hsmall e (nativeTraceEdgeEndMap hR hsmall e x) = x ∧
      ContMDiff (sphereProductModel (Dart E)) (sphereProductModel (Dart E)) ∞
        (nativeTraceEdgeEndHomeomorphInv hR hsmall e) :=
  ⟨(nativeTraceEdgeEndDiffeomorph hR hsmall e).symm_apply_apply x,
    (nativeTraceEdgeEndDiffeomorph hR hsmall e).symm.contMDiff⟩

/-- Every member of an end family over the manuscript's structures has the manuscript's boundary slices. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere))
    (Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge)
      (manuscriptUpper_compatible hR edge) a U)
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters) (s : Finset E) :
    (Q.data p (s, false)).complexStructure.freezeSmooth 0 = potentialProductStructure (Dart E) ∧
      (Q.data p (s, false)).complexStructure.freezeSmooth 1 = potentialProductStructure (Dart E) ∧
      (Q.data p (s, true)).complexStructure.freezeSmooth 1 =
        roundDiscHamiltonianPushACS (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
          (potentialProductStructure (Dart E)) :=
  ⟨(hQ p (s, false)).2.1, (hQ p (s, false)).2.2.1, (hQ p (s, true)).2.2.1⟩

/-- At a false index every member is the `J₀`-centred Cayley image of the relative Hilbert coefficient alone. -/
example {E : Type} [Fintype E] [DecidableEq E] {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E)
    (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere))
    (Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge)
      (manuscriptUpper_compatible hR edge) a U)
    (p : HilbertParameters) (s : Finset E) (q : ℝ × (Dart E → UnitSphere)) :
    (Q.data p (s, false)).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula
        (show (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) from
          (potentialProductStructure (Dart E)).toEndomorphism q.2)
        (nativeRelativeHilbertCoefficient (sphereProductForm (Dart E)) (potentialProductStructure (Dart E))
          (sphereProductInclusion (Dart E)) (sphereProductNormalize (Dart E)) (Q.support (s, false))
          (Q.cutoff (s, false))
          ((OpenPartialHomeomorph.univBall (0 : HilbertParameters) (Q.radius (s, false))) p) q) := by
  have h := (Q.coefficient p (s, false) q).2
  rw [falseBaseCoefficientZero E (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
    (manuscriptUpper_compatible hR edge) a U Q s q, zero_add] at h
  exact h

/-! ## Axioms -/

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.nativeSphereEndHomeomorph_symm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.nativeSphereEndHomeomorph_symm_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.contMDiff_nativeSphereEndHomeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.contMDiff_nativeSphereEndHomeomorph_symm

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.contMDiff_nativeTraceEdgeEndHomeomorphInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.contMDiff_nativeTraceEdgeEndHomeomorphInv

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_symm_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.coe_nativeTraceEdgeEndDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.coe_nativeTraceEdgeEndDiffeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_toHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_toHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.eq_nativeTraceEdgeEndDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.eq_nativeTraceEdgeEndDiffeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.endMapInverseSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.endMapInverseSmooth

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.endMapDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.endMapDiffeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptRef_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptRef_compatible

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.compatible_roundDiscHamiltonianPushACS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.compatible_roundDiscHamiltonianPushACS

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.boundaryUpper_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.boundaryUpper_compatible

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_mpullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.nativeTraceEdgeEndDiffeomorph_mpullback

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.boundaryCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.boundaryCompatible

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_false

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_true

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_true_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_true_pullback

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.compatibleCayleyFormula_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.compatibleCayleyFormula_eq_self

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.sphereHeightStripData_eq_of_complexStructure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.sphereHeightStripData_eq_of_complexStructure_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.originalReference_false_complexStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.originalReference_false_complexStructure

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.falseSeedRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.falseSeedRound

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.originalHeightData_false_tangentEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.originalHeightData_false_tangentEndomorphism

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.falseBaseCoefficientZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.falseBaseCoefficientZero

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.falseEndGenericAxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.falseEndGenericAxes

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.exists_height_smallCollar_endFamilies_boundaryUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.exists_height_smallCollar_endFamilies_boundaryUpper

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptEndPerturbations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptEndPerturbations

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptSmallCollarEndFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptSmallCollarEndFamilies

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.boundaryStructures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.boundaryStructures

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.endPerturbations_manuscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.endPerturbations_manuscript

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Boundary.exists_manuscriptHeight_smallCollar_endFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Boundary.exists_manuscriptHeight_smallCollar_endFamilies

end JainFirst.Unconditional.CylindricalEndData.Boundary.Audit
