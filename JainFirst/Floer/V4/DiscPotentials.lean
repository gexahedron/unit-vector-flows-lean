module

public import JainFirst.Floer.V4.Coherence
public import JainFirst.Floer.V3.Weights
public import JainFirst.TriangleFactorSymmetry
public import JainFirst.Floer.AntidiagonalCounts
public import JainFirst.GraphBranes
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.GraphBranes
import all JainFirst.TrineLagrangian

/-!
# The zero source-potential card

The vertex and edge branes must lie in the zero-potential sector. Their Maslov functions
are fixed by the actual coordinate projections and the already proved local Maslov maps.
Their disc potentials are the actual Maslov-two evaluation sums for boundary structures
of D and the prescribed lifts, not the artificially zero nullary polygon coefficient.

The local symmetry and antidiagonal results are reused below. The product count formula
and comparison with D's boundary structures remain explicit hypotheses: a local split-J
calculation alone does not discharge the simultaneous global card.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Read the three actual sphere coordinates at a vertex as a map of relative pairs. -/
def vertexProjection (φ : ∀ v, Fin 3 ≃ G.Incident v) (v : V) :
    G.vertexBranePair ⟶ trinePair := by
  let f : C(Dart E → UnitSphere, TrineProduct) :=
    ⟨fun p ↦ (p (φ v 0).val, p (φ v 1).val, p (φ v 2).val), by fun_prop⟩
  apply TopPair.ofSubsetMap (TopCat.ofHom f)
  intro p hp
  apply (trineMomentCoordinates_eq_zero_iff_mem_trine (f p)).2
  have h := (G.mem_vertexConstraint_iff_trine φ p).mp hp v
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- Read the two actual sphere coordinates of an edge as an antidiagonal pair map. -/
def edgeProjection (e : E) : Graph.edgeBranePair E ⟶
    TopPair.ofSubset (X := TopCat.of (UnitSphere × UnitSphere)) antidiagonal := by
  apply TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun p ↦ (p (e, false), p (e, true)), by fun_prop⟩)
  intro p hp
  apply Subtype.ext
  exact hp e

/-- The vertex product Maslov function is the sum of the actual trine pairings. -/
def vertexMaslov (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (B : DiscClass G.vertexConstraint) : ℤ :=
  ∑ v, trineRelativeMaslov
    (TopPair.singularHomologyMap (vertexProjection G φ v) (ModuleCat.of ℤ ℤ) 2 B)

/-- The edge product Maslov function is the sum of the actual antidiagonal pairings. -/
def edgeMaslov (B : DiscClass (Graph.edgeConstraint E)) : ℤ :=
  ∑ e, antidiagonalMaslov
    (TopPair.singularHomologyMap (edgeProjection (E := E) e) (ModuleCat.of ℤ ℤ) 2 B)

/-- The global edge Maslov function still has image divisible by four. -/
theorem four_dvd_edgeMaslov (B : DiscClass (Graph.edgeConstraint E)) :
    4 ∣ edgeMaslov (E := E) B := by
  apply Finset.dvd_sum
  intro e _
  exact four_dvd_antidiagonalMaslov _

/-- Every global edge Maslov-two evaluation fibre is empty, hence finite. -/
theorem finite_edgeEvaluationFiber
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (p : Graph.edgeConstraint E) :
    Finite (MaslovTwoEvaluationFiber J (edgeMaslov (E := E)) p) := by
  let := isEmpty_maslovTwoEvaluationFiber J (edgeMaslov (E := E)) p (fun B hB ↦ by
    have h := four_dvd_edgeMaslov (E := E) B
    rw [hB] at h
    norm_num at h)
  infer_instance

/-- The actual global edge potential vanishes for every J and every prescribed lift.
Only the explicit evaluation-fibre instance is retained in the statement. -/
theorem edge_discPotential_eq_zero
    {q : Dart E → Kˣ} (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (p : Graph.edgeConstraint E)
    [Finite (MaslovTwoEvaluationFiber J (edgeMaslov (E := E)) p)] :
    discPotential J βE (edgeMaslov (E := E)) p = 0 := by
  apply discPotential_eq_zero
  intro B hB
  have h := four_dvd_edgeMaslov (E := E) B
  rw [hB] at h
  norm_num at h

/-- The missing geometric zero-potential input for the two prescribed source branes.
Both boundary structures belong to the same D. All evaluation-fibre instances are bound. -/
def VertexEdgePotentialsZero (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∃ JV JE : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere),
    BoundaryStructureAt D (some .vertex) JV ∧ BoundaryStructureAt D (some .edge) JE ∧
    ∃ (fV : ∀ p : G.vertexConstraint,
      Finite (MaslovTwoEvaluationFiber JV (vertexMaslov G φ) p))
      (fE : ∀ p : Graph.edgeConstraint E,
      Finite (MaslovTwoEvaluationFiber JE (edgeMaslov (E := E)) p)),
    (letI := fV
      ∀ p : G.vertexConstraint, discPotential JV βV (vertexMaslov G φ) p = 0) ∧
    (letI := fE
      ∀ p : Graph.edgeConstraint E, discPotential JE βE (edgeMaslov (E := E)) p = 0)

/-- Once the actual vertex potential and boundary structures are provided, the edge
part of the missing input is discharged by the proved Maslov-four obstruction. -/
theorem vertexEdgePotentialsZero_of_vertex (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (JV JE : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJV : BoundaryStructureAt D (some .vertex) JV)
    (hJE : BoundaryStructureAt D (some .edge) JE)
    (fV : ∀ p : G.vertexConstraint,
      Finite (MaslovTwoEvaluationFiber JV (vertexMaslov G φ) p))
    (hV : letI := fV
      ∀ p : G.vertexConstraint, discPotential JV βV (vertexMaslov G φ) p = 0) :
    VertexEdgePotentialsZero G q βV βE D φ := by
  refine ⟨JV, JE, hJV, hJE, fV, finite_edgeEvaluationFiber JE, hV, ?_⟩
  intro p
  let := finite_edgeEvaluationFiber JE p
  exact edge_discPotential_eq_zero βE JE p

/-- The critical source torus also belongs to the zero-potential sector for D's actual
boundary structure. The same finite disc fibres are used in the universal potential card. -/
def CriticalTorusPotentialZero (q : Dart E → Kˣ)
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (fDisc : ∀ p : cliffordTorus (Dart E),
      Finite (MaslovTwoEvaluationFiber J (V3.torusMaslov e he) p)) : Prop :=
  BoundaryStructureAt D (some .torus) J ∧
    letI := fDisc
    ∀ p : cliffordTorus (Dart E), discPotential J βT (V3.torusMaslov e he) p = 0

/-- A global vertex product formula reduces zero curvature to the integrated local symmetry
theorem. Support classification, evaluation-degree invariance, rotation stability and the
product formula are the exact remaining hypotheses; none is inferred from cohomology. -/
theorem vertex_discPotential_eq_zero_of_local_symmetry
    {q : Dart E → Kˣ} (βV : Lift G.vertexBranePair (twistingClass q))
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (p : G.vertexConstraint) [Finite (MaslovTwoEvaluationFiber J (vertexMaslov G φ) p)]
    (Jv : V → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (pv : V → triangle) (qv : V → Fin 3 → Kˣ)
    (βv : ∀ v, BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ))
      (trineSphereBackground (qv v)))
    [∀ v, Finite (MaslovTwoEvaluationFiber (Jv v) (fun B ↦ trineRelativeMaslov B) (pv v))]
    (hq : ∀ v, ∑ i, ((qv v i : K)⁻¹) = 0)
    (hsupport : ∀ v (u : HolomorphicDisc triangleModel triangle (Jv v)),
      trineRelativeMaslov u.val.relClass = 2 → ∃ i, u.val.relClass = trineDiagonalBasis i)
    (Adm : V → SmoothAlmostComplexStructure triangleModel TrineProduct → triangle → Prop)
    (hinv : ∀ v, TriangleEvaluationDegreeInvariance (Adm v))
    (hstable : ∀ v, TriangleAdmissibleRotationStable (Adm v))
    (hAdm : ∀ v, Adm v (Jv v) (pv v))
    (hproduct : discPotential J βV (vertexMaslov G φ) p =
      ∑ v, discPotential (Jv v) (βv v) (fun B ↦ trineRelativeMaslov B) (pv v)) :
    discPotential J βV (vertexMaslov G φ) p = 0 := by
  rw [hproduct]
  apply Finset.sum_eq_zero
  intro v _
  exact triangle_discPotential_eq_zero_of_symmetry (Jv v) (pv v) (βv v) (hq v)
    (hsupport v) (hinv v) (hstable v) (hAdm v)

/-- A global edge product formula reduces zero curvature to the unconditional local
antidiagonal calculation, for any boundary structures and prescribed coefficient lifts. -/
theorem edge_discPotential_eq_zero_of_local
    {q : Dart E → Kˣ} (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (p : Graph.edgeConstraint E)
    [Finite (MaslovTwoEvaluationFiber J (edgeMaslov (E := E)) p)]
    (Je : E → SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere))
    (pe : E → antidiagonal)
    (χe : E → CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ))
      (TopCat.of (UnitSphere × UnitSphere)))
    (βe : ∀ e, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (UnitSphere × UnitSphere)) antidiagonal)
      (ModuleCat.of ℤ (Additive Kˣ)) (χe e))
    [∀ e, Finite (MaslovTwoEvaluationFiber (Je e) antidiagonalMaslov (pe e))]
    (hproduct : discPotential J βE (edgeMaslov (E := E)) p =
      ∑ e, discPotential (Je e) (βe e) antidiagonalMaslov (pe e)) :
    discPotential J βE (edgeMaslov (E := E)) p = 0 := by
  rw [hproduct]
  apply Finset.sum_eq_zero
  intro e _
  exact antidiagonal_discPotential_eq_zero (Je e) (βe e) (pe e)

end JainFirst.Floer.V4
