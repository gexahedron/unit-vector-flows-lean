module

public import JainFirst.Floer.CompletedMirrorComparison
public import JainFirst.Floer.GeometricIntersection
public import JainFirst.Floer.GraphWeights
public import JainFirst.Floer.LocalPearlReduction
public import JainFirst.Floer.SphereProduct
public import JainFirst.Floer.SplitCohomology

/-!
# Assembling geometric graph models

The last bridge takes actual geometric count complexes for the two
constraints, together with their split comparisons and the completed
mirror comparison. The open construction of this simultaneous model is
stated explicitly.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

/-- The smooth ambient product is indexed by the half-edges. The two labels
select the vertex and edge constraints, respectively. -/
abbrev graphLabels {V E : Type} [Fintype E] (G : Graph V E) (b : Bool) :
    Set (Dart E → UnitSphere) :=
  Bool.rec G.vertexConstraint (Graph.edgeConstraint E) b

/-- View the two relative lifts as a family on the two labels. -/
def graphLifts {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
    (vertexLift : Lift G.vertexBranePair (twistingClass q))
    (edgeLift : Lift (Graph.edgeBranePair E) (twistingClass q)) (b : Bool) :
    Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (graphLabels G b))
      (twistingClass q) :=
  Bool.rec vertexLift edgeLift b

/-- The split-model cochain comparison in §5, using an ordered list of the local
factors. The factor nonvanishing is the conclusion supplied by Lemmas 4.2 and 4.3
after local pearl-to-chord comparison (Biran–Cornea, Theorem 2.3.1(iii)). -/
def HasSplitSelfModel (n : ℕ) (C : FloerTensor.PeriodicComplex K) : Prop :=
  ∃ factors : Fin n → FloerTensor.PeriodicComplex K,
    (∀ i, Nontrivial ((factors i).homology 0)) ∧
    PeriodicComparison C (tensorSelfComplex n factors)

/-- The checked finite Künneth calculation applied to a split self model. -/
theorem even_nontrivial_of_splitSelfModel (n : ℕ) (C : FloerTensor.PeriodicComplex K)
    (h : HasSplitSelfModel n C) : Nontrivial (C.homology 0) := by
  obtain ⟨factors, hFactors, comparison⟩ := h
  exact even_nontrivial_of_periodicComparison comparison
    (tensorSelfComplex_even_nontrivial n factors hFactors)

/-- Simultaneous graph model construction needed for §5. This bridge combines
the generic geometric foundations of §3 (Smith §2.4), the two local pearl
comparisons of §4 (Biran–Cornea, Theorem 2.3.1(iii)), and the restriction of
the completed Smith comparison to the two graph branes. -/
def GraphModelConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic →
    ∀ (q : Dart E → Kˣ),
    (∀ e, q (e, false) = q (e, true)) →
    (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) →
    ∀ (βV : Lift G.vertexBranePair (twistingClass q))
      (βE : Lift (Graph.edgeBranePair E) (twistingClass q)),
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart E)) (graphLabels G))
      (chordFinite : ∀ X Y, Fintype (D.Generators X Y))
      (rigidFinite : D.RigidFiniteness),
      letI := chordFinite
      letI := fun n X x z ↦ rigidFinite n X x z
      ∃ (hdegree : D.CountParity) (hboundary : D.CountBoundary),
        let C := D.weightedCategory (graphLifts G q βV βE) hdegree hboundary
        ∃ (hV : C.m.curvature false = 0) (hE : C.m.curvature true = 0),
          (¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty →
            ∀ t x, (D.pairData false true).hamiltonian (t, x) = 0) ∧
          HasSplitSelfModel (Fintype.card V) (C.curvatureZero.homComplex
            ⟨false, hV⟩ ⟨false, hV⟩) ∧
          HasSplitSelfModel (Fintype.card E) (C.curvatureZero.homComplex
            ⟨true, hE⟩ ⟨true, hE⟩) ∧
          HasCompletedMirrorComparison C.curvatureZero (fun d ↦ (q d : K))

/-- The graph intersection follows once the simultaneous geometric model is available.
The hypothesis is open, including the geometric construction of coherent data
and the comparison of the resulting complexes. -/
theorem weightedSphereIntersection_of_graphModels (h : GraphModelConstruction) :
    WeightedSphereIntersection.{v} := by
  apply weightedSphereIntersection_of_small
  intro V E _ _ _ G hlo hc q he hv
  obtain ⟨⟨βV⟩, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hv
  obtain ⟨D, fG, fR, hdegree, hboundary, hV, hE, hzero, sV, sE, hm⟩ :=
    h G hlo hc q he hv βV βE
  let := fG
  let := fun n X x z ↦ fR n X x z
  let C := D.weightedCategory (graphLifts G q βV βE) hdegree hboundary
  let P : C.CurvatureZeroObject := ⟨false, hV⟩
  let Q : C.CurvatureZeroObject := ⟨true, hE⟩
  have nonzero (X : C.CurvatureZeroObject) (n : ℕ)
      (s : HasSplitSelfModel n (C.curvatureZero.homComplex X X)) :
      Nontrivial (C.curvatureZero.HomCohomology X X) := by
    let := even_nontrivial_of_splitSelfModel _ _ s
    exact (Subtype.val_injective.comp
      (C.curvatureZero.homComplexHomologyEquiv X X 0).injective).nontrivial
  exact D.intersection_of_completedMirror (graphLifts G q βV βE) hdegree hboundary _
    hm P Q hzero (nonzero P _ sV) (nonzero Q _ sE)

end JainFirst.Floer
