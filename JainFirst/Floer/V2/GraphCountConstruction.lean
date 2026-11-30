module

public import JainFirst.Floer.V2.CountFunctor
public import JainFirst.Floer.V2.SmithReduction
public import JainFirst.Floer.V2.MonotoneCounts
public import JainFirst.Floer.V2.BubblePotentials
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.MonotoneCounts

/-!
# A checked count-level graph reduction

This file deliberately does not call its premise an honest Floer construction. Regular
Morse/pearl self-models, their homotopy-unit extension, and a coherent analytic realization
still have to be supplied. The statement is the smaller conditional reduction that can be
checked with the present definitions. In particular no completed mirror comparison is a
premise, and the functor is required to have the actual mixed polygon coefficients.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V2

/-- A universal and a critical decoration of the torus share its geometric support. -/
def decoration : Option Label → Label
  | none => .torus
  | some X => X

/-- The four decorated labels have exactly three actual Lagrangian supports. -/
abbrev decoratedLabels {V E : Type} [Fintype E] (G : Graph V E) :=
  graphLabels G ∘ decoration

private def torusPoint (ι : Type) : cliffordTorus ι :=
  ⟨fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩, fun _ ↦ by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]⟩

/-- The prescribed relative lifts on the three source objects. -/
def sourceLifts {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q)) :
    ∀ X, Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (graphLabels G X)) (twistingClass q)
  | .vertex => βV
  | .edge => βE
  | .torus => βT

/-- Count-level premises on one actual datum. Finiteness witnesses are explicit arguments,
so the proposition cannot lose them through section-variable capture. The source weights
come from lifts of the prescribed sphere background. The universal character and its
normalization still require geometric realization, as documented in the catalogue. -/
def GraphCountPremises {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : D.RigidFiniteness)
    (fSource : (pullbackGeometry D (some : Label → Option Label)).RigidFiniteness) : Prop :=
  PerturbationCore D ∧
  letI := fG
  letI := fun n X x z ↦ fR n X x z
  let S := pullbackGeometry D (some : Label → Option Label)
  letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  letI := fun n X x z ↦ fSource n X x z
  ∃ βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q),
  let w := (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere))
    (graphLabels G) (sourceLifts G q βV βE βT)).toAddMonoidHom
  ∃ (hdegree : S.CountParity) (hboundary : WeightedBoundary S w),
  let C := monotoneCategory S w hdegree hboundary
  ∃ (roots : Dart E → Kˣ) (_hroot : ∀ d, (roots d : K) ^ 2 = (q d : K))
    (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G) →+
      Additive (EquatorJacobian.Completion roots)ˣ),
  let potential := algebraMap (EquatorJacobian.Laurent (Dart E) K)
    (EquatorJacobian.Completion roots) (EquatorJacobian.laurentPotential (fun d ↦ (q d : K)))
  ∃ (hsquare : ∀ X : Label, MixedScalarSquare D wR none (some X) potential)
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D wR none some potential hsquare X),
    OwnCountFunctor D wR none some potential hsquare C F hobj ∧
    ExactCountExtension C F .torus ∧
    (∀ p, Function.Bijective (F.matrixFactorizationCohomologyMap .torus .torus p)) ∧
    Nontrivial (C.HomCohomology .vertex .vertex) ∧
    Nontrivial (C.HomCohomology .edge .edge) ∧
    (¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
      ∀ t x, (D.pairData (some .vertex) (some .edge)).hamiltonian (t, x) = 0)

/-- The open global count-level construction. This is not an assertion that a regular
Morse/pearl realization has been constructed. Its local nonvanishing, own-count functor,
generator comparison and generation premises remain open geometric cards. -/
def CountLevelConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ q : Dart E → Kˣ,
    (∀ e, q (e, false) = q (e, true)) →
    (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) →
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart E)) (decoratedLabels G))
      (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : D.RigidFiniteness)
      (fSource : (pullbackGeometry D (some : Label → Option Label)).RigidFiniteness),
      GraphCountPremises G q βV βE D fG fR fSource

/-- The audited zero-one-form datum fails these premises before any count comparison.
This is a statement about each specified degenerate datum, independent of the conjecture. -/
theorem zeroPolygonHamiltonian_not_graphCountPremises
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.zeroPolygonHamiltonian.Generators X Y))
    (fR : D.zeroPolygonHamiltonian.RigidFiniteness)
    (fSource : (pullbackGeometry D.zeroPolygonHamiltonian
      (some : Label → Option Label)).RigidFiniteness)
    (X Y : Option Label) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : Dart E → UnitSphere) (hH : (D.pairData X Y).hamiltonian (t, x) ≠ 0) :
    ¬ GraphCountPremises G q βV βE D.zeroPolygonHamiltonian fG fR fSource :=
  fun h ↦ zeroPolygonHamiltonian_not_perturbationCore D X Y t ht x hH h.1

/-- The exact degeneracy condition in the audit is impossible on the torus support, which
contains the constant tuple `(1,0,0)`. No weighted intersection assumption is needed. -/
theorem zeroPolygonHamiltonian_not_graphCountPremises_of_no_constant_torus
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.zeroPolygonHamiltonian.Generators X Y))
    (fR : D.zeroPolygonHamiltonian.RigidFiniteness)
    (fSource : (pullbackGeometry D.zeroPolygonHamiltonian
      (some : Label → Option Label)).RigidFiniteness)
    (hno : ∀ c : D.Generators none none,
      ∃ s t : ChordInterval, c.val s ≠ c.val t) :
    ¬ GraphCountPremises G q βV βE D.zeroPolygonHamiltonian fG fR fSource :=
  fun h ↦ zeroPolygonHamiltonian_not_matchesEnds_of_no_constant_self D none
    (torusPoint (Dart E)) hno h.1.1

/-- A checked graph reduction from the explicit count-level premises. The completed
mirror comparison is derived from this datum's functor, its torus comparison and generation;
it is not included in `CountLevelConstruction`. -/
theorem weightedSphereIntersection_of_countLevel (h : CountLevelConstruction) :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  obtain ⟨D, fG, fR, fSource, hcore, βT, hdegree, hboundary,
    roots, hroot, wR, hsquare, F, hobj, hcounts, hext, hgen, hV, hE, hzero⟩ :=
    h G hlo hc q he hv βV βE
  let := fG
  let := fun n X x z ↦ fR n X x z
  let S := pullbackGeometry D (some : Label → Option Label)
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let := fun n X x z ↦ fSource n X x z
  let w := (PolygonClass.evaluate (X := TopCat.of (Dart E → UnitSphere))
    (graphLabels G) (sourceLifts G q βV βE βT)).toAddMonoidHom
  let C := monotoneCategory S w hdegree hboundary
  have hmirror := completedComparison_of_exactCountExtension C (fun d ↦ (q d : K))
    roots hroot F .torus hext hgen
  have hmixed := mixedCohomology_of_completedMirror C (fun d ↦ (q d : K)) hmirror
    .vertex .edge hV hE
  by_contra hn
  exact hn (intersection_of_nontrivial S w hdegree hboundary .vertex .edge (hzero hn) hmixed)

end JainFirst.Floer.V2
