module

public import JainFirst.Floer.V3.Cards.Normalization
import all JainFirst.Floer.V3.Cards.Normalization
import all JainFirst.Floer.V3.Cards.NormalizationCoordinates
import all JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.Floer.V3.Cards.NormalizationLifts
import all JainFirst.Floer.V3.Cards.NormalizationCritical
import all JainFirst.Floer.V3.Cards.NormalizationBase
import all JainFirst.Floer.V3.Cards.NormalizationPinned
import all JainFirst.Floer.V3.Weights

/-!
# Fixed coefficient choices for the paper's conditional reduction

These are the integrated singular-cochain constructions, with their choices fixed before
the geometric datum is quantified. In particular there is no hypothesis asserting the
existence of compatible universal weights. The source character retains the end
normalization of `PolygonClass.evaluate`. The universal character is defined on every
decorated polygon class, rather than only on the classes represented by counted curves.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)

/-- The actual round Clifford-torus coordinates used by the integrated normalization. -/
abbrev torusCoordinates := normalizationTorusCoordinates (E := E)

/-- The standard singular winding cocycle, with the proved hemisphere orientation. -/
abbrev windingCocycle := normalizationWindingCocycle (torusCoordinates (E := E)) false

omit [Fintype E] in
/-- The chosen winding cocycle vanishes on every singular two-boundary. -/
theorem windingCocycle_closed (i : Dart E) :
    (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of (cliffordTorus (Dart E))))
      (ModuleCat.of ℤ ℤ)).d 2 1 ≫ windingCocycle (E := E) i = 0 := by
  have h := WindingRepresentative_holds (torusCoordinates (E := E)) false
  unfold WindingRepresentative at h
  exact (h i).1

/-- Winding on every decorated polygon class, including classes with open ends. -/
abbrev boundaryWinding := normalizationBoundaryWinding G (windingCocycle (E := E))
  (windingCocycle_closed (E := E))

/-- The universal reference lift has actual hemisphere weights `1,qᵢ`. -/
abbrev universalLift := normalizationTorusLift (torusCoordinates (E := E))
  TorusCoordinates_holds q

/-- A fixed family of nonzero critical monodromies; its defining equation is proved below. -/
def criticalRoots : Dart E → Kˣ := Classical.choose (exists_cliffordMonodromy q)

omit [Fintype E] in
/-- The critical-point equations require no extra hypothesis. -/
theorem criticalRoots_sq (i : Dart E) :
    (criticalRoots q i : K) ^ 2 = (q i : K) :=
  Classical.choose_spec (exists_cliffordMonodromy q) i

/-- The critical torus lift is built from the reference lift and actual boundary winding. -/
abbrev criticalLift := normalizationCriticalLift G q (criticalRoots q) (boundaryWinding G)
  (windingCocycle (E := E))
  (UniversalBoundaryWinding_holds G (windingCocycle (E := E))
    (windingCocycle_closed (E := E)))
  (universalLift q)

variable (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

/-- The source character uses the prescribed vertex and edge lifts and the fixed torus lift. -/
abbrev sourceWeight :=
  (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
    (V2.sourceLifts G q βV βE (criticalLift G q))).toAddMonoidHom

/-- The common base evaluation agrees with that precise source character on open classes. -/
abbrev baseWeight := normalizationBaseEvaluation G q βV βE (criticalLift G q)
  (universalLift q)

/-- The completed universal character used by the actual mixed counts. -/
abbrev completedWeight := normalizationPinnedCharacter G (criticalRoots q)
  (baseWeight G q βV βE) (boundaryWinding G)

/-- The original completed Laurent potential, with the critical completion fixed. -/
abbrev completedPotential := algebraMap (EquatorJacobian.Laurent (Dart E) K)
  (EquatorJacobian.Completion (criticalRoots q))
    (EquatorJacobian.laurentPotential (fun i ↦ (q i : K)))

/-- All seven coefficient obligations of the V4 root are discharged for the fixed choices.
None of these conjuncts is an external or adaptation assumption in the new reduction. -/
theorem coefficient_normalization :
    WindingRepresentative (torusCoordinates (E := E)) false (windingCocycle (E := E)) ∧
    UniversalBoundaryWinding G (boundaryWinding G) (windingCocycle (E := E)) ∧
    TorusPeriodNormalization G (torusCoordinates (E := E)) TorusCoordinates_holds
      (boundaryWinding G) ∧
    TorusLiftNormalization q (torusCoordinates (E := E)) TorusCoordinates_holds
      (universalLift q) ∧
    CriticalLiftNormalization G q (criticalRoots q) (boundaryWinding G)
      (criticalLift G q) (universalLift q) ∧
    CompatibleBaseEvaluation G q βV βE (criticalLift G q) (universalLift q)
      (baseWeight G q βV βE) ∧
    PinnedWeights G q (criticalRoots q) βV βE (criticalLift G q)
      (baseWeight G q βV βE) (boundaryWinding G) (completedWeight G q βV βE) := by
  have hω := WindingRepresentative_holds (torusCoordinates (E := E)) false
  have hν := UniversalBoundaryWinding_holds G (windingCocycle (E := E))
    (fun i ↦ (hω i).1)
  have hbase := CompatibleBaseEvaluation_holds G q βV βE (criticalLift G q)
    (universalLift q)
  exact ⟨hω, hν,
    TorusPeriodNormalization_holds G _ _ _ hν TorusCoordinates_holds hω,
    TorusLiftNormalization_holds _ TorusCoordinates_holds q,
    CriticalLiftNormalization_holds G q (criticalRoots q) _ _ hν _, hbase,
    PinnedWeights_holds G q (criticalRoots q) βV βE (criticalLift G q)
      (universalLift q) _ _ _ hbase hν⟩

end JainFirst.PaperFaithful
