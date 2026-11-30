module

public import JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V3.Weights

/-!
# The pinned completion character

The character is the product of the compatible base evaluation with the tautological
Laurent holonomy. Both are homomorphisms on all polygon classes. Vanishing of the actual
universal-side winding on source classes gives the exact prescribed source restriction.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E]

/-- Tautological Laurent holonomy as an additive character of the winding lattice. -/
def normalizationHolonomyCharacter (roots : Dart E → Kˣ) :
    (Dart E → ℤ) →+ Additive (EquatorJacobian.Completion roots)ˣ where
  toFun b := Additive.ofMul (tautologicalHolonomy roots b)
  map_zero' := by simp [tautologicalHolonomy]
  map_add' a b := by
    change tautologicalHolonomy roots (a + b) =
      tautologicalHolonomy roots a * tautologicalHolonomy roots b
    simp [tautologicalHolonomy, zpow_add, Finset.prod_mul_distrib]

variable (G : Graph V E)

/-- The completed character, defined on every decorated polygon class. -/
def normalizationPinnedCharacter (roots : Dart E → Kˣ)
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ)) :
    PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive (EquatorJacobian.Completion roots)ˣ :=
  ((Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom).toAdditive.comp
    wBase) + (normalizationHolonomyCharacter roots).comp ν

/-- The character has the required coefficient on every class, hence on every count. -/
theorem normalizationPinnedCharacter_apply (roots : Dart E → Kˣ)
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ))
    (B : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G)) :
    Additive.toMul (normalizationPinnedCharacter G roots wBase ν B) =
      Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom
        (Additive.toMul (wBase B)) * tautologicalHolonomy roots (ν B) := by
  unfold normalizationPinnedCharacter normalizationHolonomyCharacter
  rfl

/-- The base and winding cards discharge both frozen restrictions of `PinnedWeights`. -/
theorem PinnedWeights_holds (q roots : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q))
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ))
    (ω : ∀ _i : Dart E,
      (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of (cliffordTorus (Dart E))))
        (ModuleCat.of ℤ ℤ)).X 1 ⟶ ModuleCat.of ℤ ℤ)
    (hbase : CompatibleBaseEvaluation G q βV βE βT βU wBase)
    (hν : UniversalBoundaryWinding G ν ω) :
    PinnedWeights G q roots βV βE βT wBase ν
      (normalizationPinnedCharacter G roots wBase ν) := by
  constructor
  · intro B
    rw [normalizationPinnedCharacter_apply, hbase.1 B, hν.2 B]
    simp [tautologicalHolonomy]
  · exact normalizationPinnedCharacter_apply G roots wBase ν

/-- The all-class equation uniquely determines the completion character. -/
theorem pinnedWeights_unique (q roots : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q))
    (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive Kˣ)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ))
    {wR wR' : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      Additive (EquatorJacobian.Completion roots)ˣ}
    (h : PinnedWeights G q roots βV βE βT wBase ν wR)
    (h' : PinnedWeights G q roots βV βE βT wBase ν wR') : wR = wR' := by
  apply AddMonoidHom.ext
  intro B
  exact (h.2 B).trans (h'.2 B).symm

end JainFirst.Floer.V3
