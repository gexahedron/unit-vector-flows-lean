module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.Boundary
public import JainFirst.Floer.StableDiscs
public import JainFirst.NativeInterface.Weights
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.PolygonGluing

/-!
# V2 full building carrier, geometric convergence, exhaustion and cross-class extraction

V1 map: `StableExtractionAcceptance`, `GromovTopologyAcceptance`,
`BoundaryExhaustionAcceptance`, `CompactificationAcceptance` are superseded here.
`EnergyIndexBoundAcceptance`, `EndGluingAcceptance`, `CodimensionOneFaces`,
`ConstantStripBubble`, `ConstantStripBubbleGluingAcceptance` remain unchanged,
re-exported, and are used only with the realized carrier and convergence below.
`bubbleInclusive_of_compactification` is replaced by the V2 adapter below.

Full buildings are finite trees of actual expanded main polygons (including stationary
unary maps), holomorphic discs, spheres and constant stabilizers. No bound on their
indices or number of bubbles is imposed in the carrier. Geometric convergence is fixed
by smooth convergence off nodes, degenerating conformal charts, energy and integral class.
Construction, stability/exterior-end validation and the extraction theorem remain open.
A supplied convergence relation is accepted only if it is equivalent to that definition.
The negative-witness lemma requires a sequence/building on which the relations differ:
there is no unconditional rejection of an arbitrary relation that happens to be correct.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- Actual main maps and all disc/sphere bubbles, before any index exclusion. -/
inductive BuildingComponent
  | main (n : ℕ) (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (d : Domain n)
      (u : Floer.FilledPolygon (D.expand n X d) (L ∘ Floer.FloerGeometry.sideLabels X)
        (D.endPaths X x z))
  | disc (a : O) (u : Floer.HolomorphicDisc I (L a) (J a))
  | sphere (a : O) (structureAtNode : SmoothAlmostComplexStructure I M)
      (u : Floer.HolomorphicSphere structureAtNode)

/-- Source of a component in its affine chart; infinity is retained on spheres. -/
def BuildingComponent.source : BuildingComponent D J → Set (OnePoint ℂ)
  | .main _ _ _ _ d _ => (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface
  | .disc _ _ => (fun w : ℂ ↦ (w : OnePoint ℂ)) '' Floer.closedDisc
  | .sphere _ _ _ => univ

/-- Actual component map, restricted to its declared source. -/
def BuildingComponent.map : BuildingComponent D J → OnePoint ℂ → M
  | .main _ _ _ _ _ u => fun w ↦ w.elim (u.solution.toFun 0) u.solution.toFun
  | .disc _ u => fun w ↦ w.elim (u.val 0) u.val
  | .sphere _ _ u => u.val

/-- Actual component energy, without an independently supplied energy list. -/
def BuildingComponent.energy : BuildingComponent D J → ℝ
  | .main _ _ _ _ _ u => u.solution.energy
  | .disc _ u => u.val.area form
  | .sphere _ _ u => u.area form

/-- Actual integral class in the common labelled mapping-cone group.
Main polygons use the same signed output convention as the counts. -/
def BuildingComponent.class : BuildingComponent D J → RelativeClass L
  | .main _ X _ _ _ u =>
      u.normalizedPolygonClassWithLabels L (Floer.FloerGeometry.sideLabels X)
  | .disc a u => JainFirst.PolygonClass.disc (X := TopCat.of M) L a u.val.relClass
  | .sphere a _ u => JainFirst.PolygonClass.disc (X := TopCat.of M) L a
      ((Floer.StableDiscComponent.sphere u : Floer.StableDiscComponent (L a) _).relClass)

/-- Boundary flags of a component. Chord punctures are handled separately as ends. -/
def BuildingComponent.boundary : BuildingComponent D J → Set (OnePoint ℂ)
  | .main _ _ _ _ d _ =>
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (d.surface ∩ Floer.discBoundary)
  | .disc _ _ => (fun w : ℂ ↦ (w : OnePoint ℂ)) '' Floer.discBoundary
  | .sphere _ _ _ => ∅

/-- All external or internal chord paths on a main component. -/
def BuildingComponent.ends : BuildingComponent D J → List C(Floer.ChordInterval, M)
  | .main _ X x z _ _ => List.ofFn (D.endPaths X x z)
  | .disc _ _ => []
  | .sphere _ _ _ => []

/-- The actual compactified puncture associated with an end. -/
def BuildingComponent.endPoint : BuildingComponent D J → ℕ → Option (OnePoint ℂ)
  | .main n _ _ _ d _, i =>
      if h : i < n + 1 then some (d.puncture ⟨i, h⟩ : OnePoint ℂ) else none
  | .disc _ _, _ => none
  | .sphere _ _ _, _ => none

/-- Target structure frozen at a source point, as an actual tangent endomorphism. -/
def BuildingComponent.structure : (c : BuildingComponent D J) → OnePoint ℂ →
    (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y
  | .main n X _ _ d _, w, y =>
      ((D.polygonData n X d).complexStructure (w.elim 0 id)).toEndomorphism y
  | .disc a _, _, y => (J a).toEndomorphism y
  | .sphere _ Q _, _, y => Q.toEndomorphism y

/-- The actual Hamiltonian one-form of every component; bubbles have zero perturbation. -/
def BuildingComponent.oneForm : BuildingComponent D J → ℂ → ℂ → M → ℝ
  | .main n X _ _ d _, z, v, x => NativeInterface.oneForm (D.polygonData n X d) z v x
  | .disc _ _, _, _, _ => 0
  | .sphere _ _ _, _, _, _ => 0

/-- Actual labelled boundary arcs of a component. -/
def BuildingComponent.side (c : BuildingComponent D J) (a : O) : Set (OnePoint ℂ) := by
  classical
  exact match c with
  | .main _ X _ _ d _ => (fun z : ℂ ↦ (z : OnePoint ℂ)) ''
      {z | ∃ i, Floer.FloerGeometry.sideLabels X i = a ∧ z ∈ d.side i}
  | .disc b _ => if a = b then
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Floer.discBoundary else ∅
  | .sphere _ _ _ => ∅

/-- Convergence of the actual pulled-back one-forms and almost complex structures. -/
def EquationConverges
    (source : ℕ → ℂ → ℂ → M → ℝ)
    (sourceJ : ℕ → ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (target : ℂ → ℂ → M → ℝ)
    (targetJ : ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (r : ℕ → Floer.SphereAutomorphism) (locus : Set ℂ) : Prop :=
  ∀ x : M, ∀ K : Set (ℂ × E), IsCompact K →
    K ⊆ locus ×ˢ (extChartAt I x).target → ∀ k : ℕ,
    (∀ v ∈ ({1, Complex.I} : Set ℂ),
      let φ := fun m (z : ℂ) ↦ ((r m) (z : OnePoint ℂ)).elim 0 id
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
        (fun q : ℂ × E ↦ source m (φ m q.1) (fderiv ℝ (φ m) q.1 v)
          ((extChartAt I x).symm q.2)) (locus ×ˢ (extChartAt I x).target))
        (iteratedFDerivWithin ℝ k
          (fun q : ℂ × E ↦ target q.1 v ((extChartAt I x).symm q.2))
          (locus ×ˢ (extChartAt I x).target)) atTop K) ∧
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
      (fun q : ℂ × E ↦ inTangentCoordinates I I id id
        (sourceJ m (((r m) (q.1 : OnePoint ℂ)).elim 0 id)) x
        ((extChartAt I x).symm q.2)) (locus ×ˢ (extChartAt I x).target))
      (iteratedFDerivWithin ℝ k (fun q : ℂ × E ↦
        inTangentCoordinates I I id id (targetJ q.1) x ((extChartAt I x).symm q.2))
        (locus ×ˢ (extChartAt I x).target)) atTop K

/-- Smooth map convergence in every spherical source chart, including the chart at
infinity. Testing only compact sets in the finite affine plane would miss that point. -/
def AllChartMapConverges (source : ℕ → OnePoint ℂ → M) (target : OnePoint ℂ → M)
    (r : ℕ → Floer.SphereAutomorphism) (locus : Set (OnePoint ℂ)) : Prop :=
  ∀ σ : Floer.SphereAutomorphism, ∀ K : Set ℂ, IsCompact K →
    (∀ w ∈ K, σ (w : OnePoint ℂ) ∈ locus) →
    ∀ y : M, (∀ w ∈ K, target (σ (w : OnePoint ℂ)) ∈ (extChartAt I y).source) →
    ∀ k : ℕ, let S := {w : ℂ | σ (w : OnePoint ℂ) ∈ locus}
      TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y (source m (r m (σ (w : OnePoint ℂ))))) S)
        (iteratedFDerivWithin ℝ k
          (fun w : ℂ ↦ extChartAt I y (target (σ (w : OnePoint ℂ)))) S) atTop K

/-- An ordinary node or a broken chord end. -/
inductive BuildingLink
  | node (parent child : OnePoint ℂ)
  | breaking (parentEnd childEnd : ℕ)

/-- Actual flags of all half-edges at a vertex. Both flags of a self-node are
retained. Supplying `none` for every end gives the list of ordinary nodal flags only. -/
def graphFlags {vertices nodes : ℕ}
    (first second : Fin nodes → Fin vertices) (link : Fin nodes → BuildingLink)
    (endPoint : Fin vertices → ℕ → Option (OnePoint ℂ)) (v : Fin vertices) :
    List (OnePoint ℂ) := by
  classical
  exact (List.ofFn fun e : Fin nodes ↦
    let left := match link e with
      | .node p _ => some p
      | .breaking i _ => endPoint (first e) i
    let right := match link e with
      | .node _ q => some q
      | .breaking _ j => endPoint (second e) j
    (if first e = v then left.toList else []) ++
      (if second e = v then right.toList else [])).flatten

/-- Real special-point count: boundary points contribute one and interior points two.
Duplicates, including a mark used to record a node, are counted only once. -/
def specialPointCount (boundary : Set (OnePoint ℂ)) (points : List (OnePoint ℂ)) : ℕ := by
  classical
  exact ((points.dedup).map fun p ↦ if p ∈ boundary then 1 else 2).sum

/-- The actual stabilizer of a component with its ends, marks, equation and map.
This detects stationary chord strips, whose maps need not be constant in time. -/
def ComponentAutomorphisms (source : Set (OnePoint ℂ)) (map : OnePoint ℂ → M)
    (side : O → Set (OnePoint ℂ)) (endPoint : ℕ → Option (OnePoint ℂ))
    (marks : List (OnePoint ℂ)) (K : ℂ → ℂ → M → ℝ)
    (Q : OnePoint ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) :=
  {r : Floer.SphereAutomorphism |
    r '' source = source ∧ EqOn map (fun w ↦ map (r w)) source ∧
    (∀ a, r '' side a = side a) ∧
    (∀ i p, endPoint i = some p → r p = p) ∧ (∀ p ∈ marks, r p = p) ∧
    ∀ (z : ℂ), (z : OnePoint ℂ) ∈ source → ∀ w x,
      let φ := fun z : ℂ ↦ (r (z : OnePoint ℂ)).elim 0 id
      K z w x = K (φ z) (fderiv ℝ φ z w) x ∧
        Q (z : OnePoint ℂ) x = Q (r (z : OnePoint ℂ)) x}

/-- Constant spheres require three complex special points; disc components three real
ones. Actual stabilizers are additionally required to be finite below. -/
def BuildingComponent.stabilityThreshold : BuildingComponent D J → ℕ
  | .sphere _ _ _ => 6
  | _ => 3

/-- Finite rooted building data. Validation is a separate predicate. -/
structure FullBuildingData where
  /-- Number of edges. -/
  edges : ℕ
  /-- All actual components, without low-index exclusions. -/
  component : Fin (edges + 1) → BuildingComponent D J
  /-- Parent of each non-root component. -/
  parent : Fin edges → Fin (edges + 1)
  /-- Actual flags at a node or chord break. -/
  link : Fin edges → BuildingLink

/-- Node matching, chord matching, rootedness and stability before boundary exclusions.
The stability inequality counts boundary nodes once, interior nodes twice. Main
components also carry their actual chord punctures. -/
def FullBuildingData.Valid (b : FullBuildingData D J) : Prop := by
  classical
  exact (∀ e, b.parent e < e.succ) ∧
    (∀ e, match b.link e with
      | .node p q => p ∈ (b.component (b.parent e)).source D J ∧
          q ∈ (b.component e.succ).source D J ∧
          (b.component (b.parent e)).map D J p = (b.component e.succ).map D J q ∧
          (p ∈ (b.component (b.parent e)).boundary D J ↔
            q ∈ (b.component e.succ).boundary D J) ∧
          ((p ∈ (b.component (b.parent e)).boundary D J) → ∃ a,
            p ∈ (b.component (b.parent e)).side D J a ∧
            q ∈ (b.component e.succ).side D J a) ∧
          (∀ y, (b.component (b.parent e)).structure D J p y =
            (b.component e.succ).structure D J q y)
      | .breaking i j =>
          0 < i ∧ j = 0 ∧ ∃ chord,
            ((b.component (b.parent e)).ends D J)[i]? = some chord ∧
            ((b.component e.succ).ends D J)[j]? = some chord) ∧
    (∀ v, (graphFlags b.parent Fin.succ b.link
      (fun v ↦ (b.component v).endPoint D J) v).Nodup) ∧
    (∀ v, Finite (ComponentAutomorphisms ((b.component v).source D J)
      ((b.component v).map D J) ((b.component v).side D J)
      ((b.component v).endPoint D J)
      (graphFlags b.parent Fin.succ b.link (fun _ _ ↦ none) v)
      ((b.component v).oneForm D J) ((b.component v).structure D J))) ∧
    ∀ v, (∃ x, ∀ w ∈ (b.component v).source D J,
      (b.component v).map D J w = x) →
      (b.component v).stabilityThreshold D J ≤ ((b.component v).ends D J).length +
        specialPointCount ((b.component v).boundary D J)
          (graphFlags b.parent Fin.succ b.link (fun _ _ ↦ none) v)

/-- The full carrier includes every stable finite tree of actual components. -/
abbrev ParametrizedBuilding := {b : FullBuildingData D J // b.Valid D J}

/-- Full building energy is the sum of actual component energies. -/
def ParametrizedBuilding.energy (b : ParametrizedBuilding D J) : ℝ :=
  ∑ v, (b.val.component v).energy D J

/-- Full integral class is the sum over every component, including every sphere. -/
def ParametrizedBuilding.class (b : ParametrizedBuilding D J) : RelativeClass L :=
  ∑ v, (b.val.component v).class D J

/-- Actual component reparametrizations and rooted-tree relabellings. -/
def BuildingReparametrizes (b c : ParametrizedBuilding D J) : Prop :=
  ∃ (e : Fin (b.val.edges + 1) ≃ Fin (c.val.edges + 1))
    (r : Fin (b.val.edges + 1) → Floer.SphereAutomorphism),
    e 0 = 0 ∧
    (∀ v, (r v) '' (b.val.component v).source D J = (c.val.component (e v)).source D J) ∧
    (∀ v w, w ∈ (b.val.component v).source D J →
      (b.val.component v).map D J w = (c.val.component (e v)).map D J (r v w)) ∧
    (∀ v a, (r v) '' (b.val.component v).side D J a =
      (c.val.component (e v)).side D J a) ∧
    (∀ v, (b.val.component v).ends D J = (c.val.component (e v)).ends D J) ∧
    (∀ v i p, (b.val.component v).endPoint D J i = some p →
      ∃ q, (c.val.component (e v)).endPoint D J i = some q ∧ r v p = q) ∧
    (∀ v (z : ℂ), (z : OnePoint ℂ) ∈ (b.val.component v).source D J → ∀ w x,
      let φ := fun z : ℂ ↦ ((r v) (z : OnePoint ℂ)).elim 0 id
      (b.val.component v).oneForm D J z w x =
        (c.val.component (e v)).oneForm D J (φ z) (fderiv ℝ φ z w) x ∧
      (b.val.component v).structure D J (z : OnePoint ℂ) x =
        (c.val.component (e v)).structure D J (r v (z : OnePoint ℂ)) x) ∧
    (∀ i, ∃ j, e (b.val.parent i) = c.val.parent j ∧ e i.succ = j.succ ∧
      match b.val.link i, c.val.link j with
      | .node p q, .node p' q' => r (b.val.parent i) p = p' ∧ r i.succ q = q'
      | .breaking k l, .breaking k' l' => k = k' ∧ l = l'
      | _, _ => False) ∧
    b.energy D J = c.energy D J ∧ b.class D J = c.class D J

/-- Quotient by generated actual geometric reparametrizations, not arbitrary convergence. -/
def buildingSetoid : Setoid (ParametrizedBuilding D J) :=
  Relation.EqvGen.setoid (BuildingReparametrizes D J)

/-- Full building carrier, including all bubbles, modulo geometric equivalence. -/
abbrev FullBuilding := Quotient (buildingSetoid D J)

/-- Energy of the chosen representative; descent is required in carrier realization. -/
def FullBuilding.energy (b : FullBuilding D J) : ℝ := b.out.energy D J

/-- Integral class of the chosen representative; descent is required explicitly. -/
def FullBuilding.class (b : FullBuilding D J) : RelativeClass L := b.out.class D J

/-- Carrier validation includes descent of all accounting data through reparametrizations. -/
def FullBuildingRealization : Prop :=
  ∀ b c : ParametrizedBuilding D J, (buildingSetoid D J).r b c →
    b.energy D J = c.energy D J ∧ b.class D J = c.class D J ∧ b.val.edges = c.val.edges

variable {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The whole smooth component locus, not the compact testing set itself. -/
def smoothBuildingLocus (b : ParametrizedBuilding D J) (v : Fin (b.val.edges + 1)) :
    Set ℂ :=
  {w | (w : OnePoint ℂ) ∈ (b.val.component v).source D J ∧
    ∀ e p q, b.val.link e = .node p q →
      (b.val.parent e = v → (w : OnePoint ℂ) ≠ p) ∧
      (e.succ = v → (w : OnePoint ℂ) ≠ q)}

/-- Full source locus before choosing an affine or infinity chart. -/
def buildingLocus (b : ParametrizedBuilding D J) (v : Fin (b.val.edges + 1)) :
    Set (OnePoint ℂ) :=
  {w | w ∈ (b.val.component v).source D J ∧
    ∀ e p q, b.val.link e = .node p q →
      (b.val.parent e = v → w ≠ p) ∧ (e.succ = v → w ≠ q)}

/-- Full Gromov convergence, with actual holomorphic rescalings and complete accounting.
The coordinate changes collapse across every node. Domain/label and inherited-end
matching are imposed by `SeidelConsistency` in the milestone coherence package.
The limit is rooted at the output: the output end `0` of the sequence is end `0` of the
root component (`external 0 = (0, 0)`), as a bubble tree is rooted at the component
carrying the output; without this a building and its re-rooting, which are different
points of `FullBuilding`, could both be limits of one sequence. -/
def ParametrizedConverges (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J) : Prop :=
  ∃ r : Fin (b.val.edges + 1) → ℕ → Floer.SphereAutomorphism,
    (∀ v, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((b.val.component v).map D J) (r v) (buildingLocus D J b v)) ∧
    (∀ v (K : Set (OnePoint ℂ)), IsCompact K → K ⊆ buildingLocus D J b v →
      ∀ᶠ m in atTop, MapsTo (r v m) K
        ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface)) ∧
    (∀ v, ∀ K : Set ℂ, IsCompact K →
      K ⊆ smoothBuildingLocus D J b v →
      (∀ e, ∀ p q, b.val.link e = .node p q →
        (b.val.parent e = v → p ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
        (e.succ = v → q ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)) →
      ∀ y : M, (∀ w ∈ K, (b.val.component v).map D J (w : OnePoint ℂ) ∈
        (extChartAt I y).source) → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun m ↦ iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
              (((r v m) (w : OnePoint ℂ)).elim 0 id)))
              (smoothBuildingLocus D J b v))
          (iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((b.val.component v).map D J (w : OnePoint ℂ)))
              (smoothBuildingLocus D J b v))
          atTop K) ∧
    (∀ e p q, b.val.link e = .node p q →
      ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
        (∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
        MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
      (∀ K' : Set (OnePoint ℂ), IsCompact K' → K' ⊆ {p}ᶜ →
        ∀ U' ∈ 𝓝 q, ∀ᶠ m in atTop,
          MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K' U')) ∧
    (∀ v K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      ∀ᶠ m in atTop, ∀ w ∈ K,
        (r v m) (w : OnePoint ℂ) ∈
          (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface) ∧
    (∀ e i j, b.val.link e = .breaking i j →
      ∃ p q, (b.val.component (b.val.parent e)).endPoint D J i = some p ∧
        (b.val.component e.succ).endPoint D J j = some q ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
          ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
            MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {p}ᶜ →
          ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop,
            MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K U)) ∧
    (∃ external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ,
      Function.Injective external ∧
      (∀ i, ((b.val.component (external i).1).ends D J)[(external i).2]? =
        some (D.endPaths X x z i)) ∧
      (∀ v i chord, ((b.val.component v).ends D J)[i]? = some chord →
        (∀ e k l, b.val.link e = .breaking k l →
          ¬ (b.val.parent e = v ∧ k = i) ∧ ¬ (e.succ = v ∧ l = i)) →
        ∃ j, external j = (v, i)) ∧
      (∀ i q, (b.val.component (external i).1).endPoint D J (external i).2 = some q →
        Tendsto (fun m ↦ (r (external i).1 m).symm
          ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q)) ∧
      external 0 = (0, 0)) ∧
    (∀ v a K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      (∀ w ∈ K, (w : OnePoint ℂ) ∈ (b.val.component v).side D J a) →
      ∀ᶠ m in atTop, ∀ w ∈ K, ∃ j,
        Floer.FloerGeometry.sideLabels X j = a ∧
        (((r v m) (w : OnePoint ℂ)).elim 0 id) ∈ (u m).val.1.side j) ∧
    (∀ v, EquationConverges
      (fun m ↦ oneForm (D.polygonData n X (u m).val.1))
      (fun m w ↦ ((D.polygonData n X (u m).val.1).complexStructure w).toEndomorphism)
      ((b.val.component v).oneForm D J)
      (fun w ↦ (b.val.component v).structure D J (w : OnePoint ℂ)) (r v)
      (smoothBuildingLocus D J b v)) ∧
    Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop (𝓝 (b.energy D J)) ∧
    (∀ᶠ m in atTop, D.configurationClass X x z (u m) = b.class D J)

/-- Full convergence is independent of representative gauges by existential descent. -/
def FullConverges (u : ℕ → D.Configurations X x z) (b : FullBuilding D J) : Prop :=
  ∃ c : ParametrizedBuilding D J, Quotient.mk _ c = b ∧
    ParametrizedConverges D J X x z u c

/-- A supplied relation must be the defined full-carrier geometric convergence. -/
def ConvergenceRealization
    (converges : (ℕ → D.Configurations X x z) → FullBuilding D J → Prop) : Prop :=
  ∀ u b, converges u b ↔ FullConverges D J X x z u b

/-- An unrelated convergence relation is rejected as soon as it disagrees on a witness. -/
theorem not_convergenceRealization_of_disagreement
    (converges : (ℕ → D.Configurations X x z) → FullBuilding D J → Prop)
    (u : ℕ → D.Configurations X x z) (b : FullBuilding D J)
    (h : ¬ (converges u b ↔ FullConverges D J X x z u b)) :
    ¬ ConvergenceRealization D J X x z converges := fun hr ↦ h (hr u b)

/-- Cross-class bounded-energy extraction, with eventual integral class stabilization. -/
def StableExtractionAcceptance : Prop :=
  ∀ u : ℕ → D.Configurations X x z, ∀ bound : ℝ,
    (∀ m, (u m).val.2.solution.energy ≤ bound) →
    ∃ (sub : ℕ → ℕ) (b : FullBuilding D J), StrictMono sub ∧
      FullConverges D J X x z (u ∘ sub) b

/-- Full boundary exhaustion is required before selecting retained faces. -/
def BoundaryExhaustionAcceptance {Face : Type}
    (admissible : Set (D.Configurations X x z)) (represent : Face → FullBuilding D J) : Prop :=
  Injective represent ∧
    (∀ f, 0 < (represent f).out.val.edges ∧ ∃ u,
      (∀ m, u m ∈ admissible) ∧ FullConverges D J X x z u (represent f)) ∧
    ∀ u b, (∀ m, u m ∈ admissible) → FullConverges D J X x z u b →
      0 < b.out.val.edges → ∃ f, represent f = b

/-- The topology on the full carrier must recover exactly full geometric convergence. -/
def GromovTopologyAcceptance [TopologicalSpace (FullBuilding D J)]
    (inclusion : D.Configurations X x z → FullBuilding D J) : Prop :=
  T2Space (FullBuilding D J) ∧ FirstCountableTopology (FullBuilding D J) ∧
    ∀ u b, Tendsto (inclusion ∘ u) atTop (𝓝 b) ↔ FullConverges D J X x z u b

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open CategoryTheory Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, Floer.DiscClass (L a) → ℤ)

/-- A full component is an actual representative of the specified native orbit. -/
def RepresentsOrbit {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (q : D.Moduli X x z) (c : BuildingComponent D J) : Prop :=
  ∃ u : D.Configurations X x z, moduliPoint D X x z u = q ∧
    c = .main n X x z u.val.1 u.val.2

/-- A disc component is exactly a representative of the actual marked evaluation fibre. -/
@[no_expose] def RepresentsDiscFibre (a : O) (p : L a)
    (f : Floer.MaslovTwoEvaluationFiber (J a) (μ a) p)
    (c : BuildingComponent D J) : Prop :=
  ∃ u : Floer.MarkedDisc (J a) 1 f.1.val,
    (Quotient.mk _ u : Floer.DiscModuli (J a) 1 f.1.val) = f.2.val ∧ c = .disc a u.map

/-- The stationary main map and the labelled disc are bound to the actual endpoint fibre. -/
@[no_expose] def RepresentsStationaryBubble : ∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    Floer.V2.StationaryBubbles D J μ n X x z →
      BuildingComponent D J → BuildingComponent D J → Prop
  | 1, X, _, z, f, main, disc =>
      main.energy D J = 0 ∧ main.ends D J = [z.val, z.val] ∧
      match f.val with
      | .inl u => RepresentsDiscFibre D J μ (X 0) ⟨z.val Floer.chordStart, z.property.1⟩ u disc
      | .inr u => RepresentsDiscFibre D J μ (X 1) ⟨z.val Floer.chordFinish,
          z.property.2.1⟩ u disc
  | 0, _, _, _, f, _, _ => nomatch f
  | _ + 2, _, _, _, f, _, _ => nomatch f

/-- Geometric realization of each retained face, before a topology is selected.
Positive faces use the very two rigid orbits; stationary faces use the actual two
labelled Maslov-two fibres. A class-preserving permutation of faces is insufficient. -/
@[no_expose] def FaceRealization {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (face : CodimensionOneFaces D J μ X x z) (b : FullBuilding D J) : Prop :=
  ∃ c : ParametrizedBuilding D J, Quotient.mk _ c = b ∧ c.val.edges = 1 ∧
    match face with
    | .inl f =>
        ∃ v w : Fin (c.val.edges + 1), v ≠ w ∧
          RepresentsOrbit D J (f.1.innerPath X) (f.1.innerTuple X x) f.2.1
            f.2.2.1.val.val (c.val.component v) ∧
          RepresentsOrbit D J (f.1.outerPath X) (f.1.replaceTuple X x f.2.1)
            (f.1.outerOutput X z) f.2.2.2.val.val (c.val.component w)
    | .inr f =>
        n = 1 ∧ ∃ v w : Fin (c.val.edges + 1), v ≠ w ∧
          RepresentsStationaryBubble D J μ n X x z f (c.val.component v) (c.val.component w)

/-- The unbroken compactification point is its actual single main component.
This commuting condition supplements the sequential topology identity. -/
def InteriorRealization {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L)
    (full : Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J) : Prop :=
  ∀ u : D.OneDimensionalPolygons X x z B,
    ∃ c : ParametrizedBuilding D J, Quotient.mk _ c = full (Sum.inl u) ∧
      c.val.edges = 0 ∧ RepresentsOrbit D J X x z u.val.val (c.val.component 0)

/-- Convergence of the actual one-dimensional quotient stratum, using native representatives. -/
def oneDimConverges {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L)
    (seq : ℕ → D.OneDimensionalPolygons X x z B) (b : FullBuilding D J) : Prop :=
  ∃ u : ℕ → D.Configurations X x z,
    (∀ m, moduliPoint D X x z (u m) = (seq m).val.val) ∧ FullConverges D J X x z u b

/-- Across-class finiteness is an explicit condition on the actual native rigid locus. -/
@[no_expose] def FiniteRealizedClassesAcceptance {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Prop :=
  (range (fun u : D.Rigid X x z ↦ D.moduliClass X x z u.val)).Finite ∧
    ∀ B : RelativeClass L,
      {u : D.Rigid X x z | D.moduliClass X x z u.val = B}.Finite

/-- Classwise finite counts plus finitely many realized classes give actual finite counts.
Both hypotheses concern the whole native rigid carrier, not a chosen subset of solutions. -/
theorem finite_rigid_of_finiteRealizedClasses {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (h : FiniteRealizedClassesAcceptance D X x z) : Finite (D.Rigid X x z) := by
  have hall : (univ : Set (D.Rigid X x z)).Finite :=
    Set.Finite.of_finite_fibers (fun u : D.Rigid X x z ↦ D.moduliClass X x z u.val)
      (by simpa only [image_univ] using h.1) (by
        intro B _
        exact (h.2 B).subset (fun _ hu ↦ Set.mem_singleton_iff.mp hu.2))
  exact Set.finite_univ_iff.mp hall

/-- The cross-class condition suffices for precisely the existing global count-finiteness
predicate. This adapter does not prove either open finiteness hypothesis. -/
theorem rigidFiniteness_of_finiteRealizedClasses
    (h : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      FiniteRealizedClassesAcceptance D X x z) : D.RigidFiniteness :=
  fun n X x z ↦ finite_rigid_of_finiteRealizedClasses D X x z (h n X x z)

/-- Compactification acceptance includes full-carrier exhaustion and the commuting
convergence identification. The retained compactification cannot select its own limits.
The native interior and retained boundary are exactly those of V1. -/
def CompactificationAcceptance
    (toFull : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L),
      Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J) : Prop :=
  FullBuildingRealization D J ∧
    ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L),
      let C := Floer.V2.StableCompactification D J μ X x z B
      Injective (toFull n X x z B) ∧
      BoundaryExhaustionAcceptance D J X x z
        {u | ∃ v : D.OneDimensionalPolygons X x z B, moduliPoint D X x z u = v.val.val}
        (fun f ↦ toFull n X x z B (Sum.inr f)) ∧
      (∀ c : C, (toFull n X x z B c).class D J = B) ∧
      (∀ f, FaceRealization D J μ X x z f.val (toFull n X x z B (Sum.inr f))) ∧
      InteriorRealization D J μ X x z B (toFull n X x z B) ∧
      ∃ top : TopologicalSpace C, letI := top
        ∃ charts : ChartedSpace (EuclideanHalfSpace 1) C, letI := charts
          CompactSpace C ∧ T2Space C ∧ FirstCountableTopology C ∧
          IsOpenEmbedding (Sum.inl : D.OneDimensionalPolygons X x z B → C) ∧
          DenseRange (Sum.inl : D.OneDimensionalPolygons X x z B → C) ∧
          (𝓡∂ 1).boundary C = range (Sum.inr :
            {e : CodimensionOneFaces D J μ X x z // Floer.V2.stableEndClass D J μ X x z e = B}
              → C) ∧
          ∀ (seq : ℕ → D.OneDimensionalPolygons X x z B) (c : C),
            Tendsto (Sum.inl ∘ seq) atTop (𝓝 c) ↔
              ∃ u : ℕ → D.Configurations X x z,
                (∀ m, moduliPoint D X x z (u m) = (seq m).val.val) ∧
                FullConverges D J X x z u (toFull n X x z B c)

/-- A single actual endpoint/arity fibre can be certified without assuming the
other arities or ordered pairs. This is the thin strip milestone contract. -/
def CompactificationFibreAcceptance {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (toFull : ∀ B : RelativeClass L,
      Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J) : Prop :=
  FullBuildingRealization D J ∧ ∀ B : RelativeClass L,
    let C := Floer.V2.StableCompactification D J μ X x z B
    Injective (toFull B) ∧
    BoundaryExhaustionAcceptance D J X x z
      {u | ∃ v : D.OneDimensionalPolygons X x z B, moduliPoint D X x z u = v.val.val}
      (fun f ↦ toFull B (Sum.inr f)) ∧
    (∀ c : C, (toFull B c).class D J = B) ∧
    (∀ f, FaceRealization D J μ X x z f.val (toFull B (Sum.inr f))) ∧
    InteriorRealization D J μ X x z B (toFull B) ∧
    ∃ top : TopologicalSpace C, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) C, letI := charts
        CompactSpace C ∧ T2Space C ∧ FirstCountableTopology C ∧
        IsOpenEmbedding (Sum.inl : D.OneDimensionalPolygons X x z B → C) ∧
        DenseRange (Sum.inl : D.OneDimensionalPolygons X x z B → C) ∧
        (𝓡∂ 1).boundary C = range (Sum.inr :
          {e : CodimensionOneFaces D J μ X x z // Floer.V2.stableEndClass D J μ X x z e = B}
            → C) ∧
        ∀ (seq : ℕ → D.OneDimensionalPolygons X x z B) (c : C),
          Tendsto (Sum.inl ∘ seq) atTop (𝓝 c) ↔
            ∃ u : ℕ → D.Configurations X x z,
              (∀ m, moduliPoint D X x z (u m) = (seq m).val.val) ∧
              FullConverges D J X x z u (toFull B c)

/-- The repaired acceptance supplies the existing bubble-inclusive compactification,
while retaining all extra full-carrier obligations in its explicit hypothesis. -/
theorem bubbleInclusive_of_compactification
    (toFull : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L),
      Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J)
    (h : CompactificationAcceptance D J μ toFull) : Floer.V2.BubbleInclusiveGluing D J μ := by
  intro n hn X x z B
  obtain ⟨_, _, _, _, _, top, charts, hc, ht, _, hi, hd, hb, _⟩ := h.2 n hn X x z B
  exact ⟨top, charts, hc, ht, hi, hd, hb⟩

end JainFirst.NativeInterface.V2
