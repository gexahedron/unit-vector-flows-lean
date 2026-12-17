module

public import JainFirst.NativeInterface.V2.SurfaceClasses

/-!
# Full graph carriers for decorated surfaces

Annular limits require graphs, including two parallel boundary nodes. A tree-only
carrier cannot express the coupled degeneration. This carrier contains native main
polygons, every sphere/disc/constant bubble, and decorated main components. Convergence
is fixed by all-order convergence off flags, collapse of both coordinate changes, and
complete actual energy/class accounting. No arbitrary convergence relation is accepted.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {A T : Type} [TopologicalSpace A] [TopologicalSpace T]
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ t, SurfaceModuli (form := form) (L := L) (P t) → RelativeClass L)
  (parameter : A → T)

/-- Actual energy of a decorated solution. -/
def surfaceEnergy (t : A) (u : (P t).Solutions (form := form) (L := L)) : ℝ :=
  ∫ w in (P t).interior,
    form.eval₂ (u.val w) ((P t).derivative (form := form) u.val w 1)
      ((P t).derivative (form := form) u.val w Complex.I)

/-- All components before any index or bubbling exclusion. -/
inductive SurfaceComponent
  | native (c : BuildingComponent D J)
  | decorated (t : A) (u : (P t).Solutions (form := form) (L := L))

/-- Actual component source, including infinity on spheres. -/
def SurfaceComponent.source : SurfaceComponent D J P → Set (OnePoint ℂ)
  | .native c => c.source D J
  | .decorated t _ => (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (P t).surface

/-- Actual component evaluation. -/
def SurfaceComponent.map : SurfaceComponent D J P → OnePoint ℂ → M
  | .native c => c.map D J
  | .decorated _ u => fun w ↦ w.elim (u.val 0) u.val

/-- All component energies, including the decorated main component. -/
def SurfaceComponent.energy : SurfaceComponent D J P → ℝ
  | .native c => c.energy D J
  | .decorated t u => surfaceEnergy P t u

/-- Integral component classes from actual maps and realized fundamental chains. -/
def SurfaceComponent.class : SurfaceComponent D J P → RelativeClass L
  | .native c => c.class D J
  | .decorated t u => classOf t (Quotient.mk _ u)

/-- Actual chord ends of every component. -/
def SurfaceComponent.ends : SurfaceComponent D J P → List C(Floer.ChordInterval, M)
  | .native c => c.ends D J
  | .decorated t _ => List.ofFn (P t).ends

/-- Actual punctures corresponding to those ends. -/
def SurfaceComponent.endPoint : SurfaceComponent D J P → ℕ → Option (OnePoint ℂ)
  | .native c, i => c.endPoint D J i
  | .decorated t _, i =>
      if h : i < (P t).endCount then some ((P t).puncture ⟨i, h⟩ : OnePoint ℂ) else none

/-- Actual labelled source boundary arcs. -/
def SurfaceComponent.side : SurfaceComponent D J P → O → Set (OnePoint ℂ)
  | .native c, a => c.side D J a
  | .decorated t _, a => (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (P t).side a

/-- Actual source boundary, with all labels retained. -/
def SurfaceComponent.boundary (c : SurfaceComponent D J P) : Set (OnePoint ℂ) :=
  ⋃ a, c.side D J P a

/-- Free boundary marks, distinguished from chord punctures and nodes. -/
def SurfaceComponent.boundaryMarks : SurfaceComponent D J P → List ℂ
  | .native _ => []
  | .decorated t _ => (P t).boundaryMarks

/-- Actual interior marks. -/
def SurfaceComponent.interiorMarks : SurfaceComponent D J P → List ℂ
  | .native _ => []
  | .decorated t _ => (P t).interiorMarks

/-- Actual Hamiltonian one-form on each component. -/
def SurfaceComponent.oneForm : SurfaceComponent D J P → ℂ → ℂ → M → ℝ
  | .native c => c.oneForm D J
  | .decorated t _ => fun z v x ↦
      v.re * (P t).hamiltonianReal z x + v.im * (P t).hamiltonianImag z x

/-- Actual complex structure on each component. -/
def SurfaceComponent.structure : SurfaceComponent D J P → OnePoint ℂ →
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x
  | .native c => c.structure D J
  | .decorated t _ => fun z ↦ ((P t).complexStructure (z.elim 0 id)).toEndomorphism

/-- Actual incidence source points, distinct from free marks. -/
def SurfaceComponent.constraintPoints : SurfaceComponent D J P → List ℂ
  | .native _ => []
  | .decorated t _ => List.ofFn (P t).constraintPoint

/-- Actual incidence values, retaining the fixed cycle/correspondence data. -/
def SurfaceComponent.constraintValues : SurfaceComponent D J P → List M
  | .native _ => []
  | .decorated t _ => List.ofFn (P t).constraintValue

/-- External special points contribute to stability, including all free marks. -/
def SurfaceComponent.specialPoints : SurfaceComponent D J P → ℕ
  | .native c => (c.ends D J).length
  | .decorated t _ => (P t).endCount + (P t).boundaryMarks.length +
      2 * (P t).interiorMarks.length

/-- Compact-source Euler characteristic, before identifying nodal flags. -/
def SurfaceComponent.euler : SurfaceComponent D J P → ℤ
  | .native (.sphere _ _ _) => 2
  | .native _ => 1
  | .decorated t _ => if (P t).kind = .annulus then 0 else 1

/-- Full finite graph, with no restriction to trees or to codimension-one components. -/
structure SurfaceBuildingData (T : Type) where
  /-- Actual compactified global domain/homotopy parameter. -/
  parameter : T
  /-- Number of components. -/
  vertices : ℕ
  /-- Number of nodes or broken ends. -/
  nodes : ℕ
  /-- Every actual component. -/
  component : Fin vertices → SurfaceComponent D J P
  /-- First vertex incident to every edge. -/
  first : Fin nodes → Fin vertices
  /-- Second vertex incident to every edge. -/
  second : Fin nodes → Fin vertices
  /-- Actual nodal flags or chord-end numbers. -/
  link : Fin nodes → BuildingLink
  /-- Interior nodes count twice in the Euler characteristic. -/
  interiorNode : Fin nodes → Bool

/-- All actual marked/nodal points, counting a free mark used as a node only once
when computing stability. Broken-end points are already chord punctures. -/
def SurfaceBuildingData.specialMarks (b : SurfaceBuildingData (T := T) D J P)
    (v : Fin b.vertices) : List (OnePoint ℂ) :=
  graphFlags b.first b.second b.link (fun _ _ ↦ none) v ++
    ((b.component v).boundaryMarks D J P).map (fun z ↦ (z : OnePoint ℂ)) ++
    ((b.component v).interiorMarks D J P).map (fun z ↦ (z : OnePoint ℂ)) ++
    ((b.component v).constraintPoints D J P).map (fun z ↦ (z : OnePoint ℂ))

/-- Real stability threshold for each actual source type. -/
def SurfaceComponent.stabilityThreshold : SurfaceComponent D J P → ℕ
  | .native c => c.stabilityThreshold D J
  | .decorated t _ => if (P t).kind = .annulus then 1 else 3

/-- Connectedness, actual matching, and the topological Euler characteristic.
Unstable constant components are excluded by the displayed special-point inequality. -/
def SurfaceBuildingData.Valid (b : SurfaceBuildingData (T := T) D J P) (χ : ℤ) : Prop := by
  classical
  exact 0 < b.vertices ∧
    (∀ v w, Relation.ReflTransGen (fun v w ↦ ∃ e,
      (b.first e = v ∧ b.second e = w) ∨ (b.first e = w ∧ b.second e = v)) v w) ∧
    (∀ e, match b.link e with
      | .node p q => p ∈ (b.component (b.first e)).source D J P ∧
          q ∈ (b.component (b.second e)).source D J P ∧
          (b.component (b.first e)).map D J P p = (b.component (b.second e)).map D J P q ∧
          (p ∈ (b.component (b.first e)).boundary D J P ↔
            q ∈ (b.component (b.second e)).boundary D J P) ∧
          (b.interiorNode e = true ↔ p ∉ (b.component (b.first e)).boundary D J P) ∧
          (p ∈ (b.component (b.first e)).boundary D J P → ∃ a,
            p ∈ (b.component (b.first e)).side D J P a ∧
            q ∈ (b.component (b.second e)).side D J P a) ∧
          ∀ x, (b.component (b.first e)).structure D J P p x =
            (b.component (b.second e)).structure D J P q x
      | .breaking i j => b.interiorNode e = false ∧ ∃ chord,
          ((b.component (b.first e)).ends D J P)[i]? = some chord ∧
          ((b.component (b.second e)).ends D J P)[j]? = some chord) ∧
    (∑ v, (b.component v).euler D J P) -
      (∑ e, if b.interiorNode e then (2 : ℤ) else 1) = χ ∧
    (∀ v, (graphFlags b.first b.second b.link
      (fun v ↦ (b.component v).endPoint D J P) v).Nodup) ∧
    (∀ v z, z ∈ (b.component v).constraintPoints D J P →
      (z : OnePoint ℂ) ∉ graphFlags b.first b.second b.link (fun _ _ ↦ none) v) ∧
    (∀ v, Finite (ComponentAutomorphisms ((b.component v).source D J P)
      ((b.component v).map D J P) ((b.component v).side D J P)
      ((b.component v).endPoint D J P) (b.specialMarks D J P v)
      ((b.component v).oneForm D J P) ((b.component v).structure D J P))) ∧
    ∀ v, (∃ x, ∀ w ∈ (b.component v).source D J P,
      (b.component v).map D J P w = x) →
      (b.component v).stabilityThreshold D J P ≤ ((b.component v).ends D J P).length +
        specialPointCount ((b.component v).boundary D J P) (b.specialMarks D J P v)

/-- Full stable graph carrier in the specified Euler characteristic. -/
abbrev SurfaceBuilding (χ : ℤ) :=
  {b : SurfaceBuildingData (T := T) D J P // b.Valid D J P χ}

/-- Total actual energy, including every component. -/
def SurfaceBuilding.energy {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ) : ℝ :=
  ∑ v, (b.val.component v).energy D J P

/-- Total actual integral class. -/
def SurfaceBuilding.class {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ) : RelativeClass L :=
  ∑ v, (b.val.component v).class D J P classOf

/-- Smooth locus of a component, excluding every incident flag. -/
def surfaceBuildingLocus {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ) (v : Fin b.val.vertices) :
    Set ℂ :=
  {w | (w : OnePoint ℂ) ∈ (b.val.component v).source D J P ∧
    ∀ e p q, b.val.link e = .node p q →
      (b.val.first e = v → (w : OnePoint ℂ) ≠ p) ∧
      (b.val.second e = v → (w : OnePoint ℂ) ≠ q)}

/-- Marks used only as nodal flags are omitted from the inherited free-mark list. -/
def freeComponentMarks {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ)
    (marks : SurfaceComponent D J P → List ℂ) (v : Fin b.val.vertices) : List ℂ := by
  classical
  exact (marks (b.val.component v)).filter (fun z ↦ ∀ e p q,
    b.val.link e = .node p q →
      (b.val.first e = v → (z : OnePoint ℂ) ≠ p) ∧
      (b.val.second e = v → (z : OnePoint ℂ) ≠ q))

/-- Every labelled free mark is inherited exactly once and at its actual limiting point. -/
def MarksConverge {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ)
    (source : ℕ → List ℂ) (target : Fin b.val.vertices → List ℂ)
    (r : Fin b.val.vertices → ℕ → Floer.SphereAutomorphism) : Prop :=
  ∃ k, ∃ h : ∀ m, (source m).length = k,
    ∃ assignment : Fin k ≃ (Σ v : Fin b.val.vertices, Fin (target v).length),
      ∀ i, Tendsto (fun m ↦ (r (assignment i).1 m).symm
        ((source m).get (Fin.cast (h m).symm i) : OnePoint ℂ)) atTop
        (𝓝 ((target (assignment i).1).get (assignment i).2 : OnePoint ℂ))

/-- Ends not used by any broken edge retain precisely the original external chord data. -/
abbrev UnmatchedEnd {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ) :=
  {q : Σ v : Fin b.val.vertices, Fin ((b.val.component v).ends D J P).length //
    ∀ e i j, b.val.link e = .breaking i j →
      ¬ (b.val.first e = q.1 ∧ i = q.2.val) ∧ ¬ (b.val.second e = q.1 ∧ j = q.2.val)}

/-- End inheritance includes the actual chord paths and actual puncture limits. -/
def EndsConverge {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ) (t : ℕ → A)
    (r : Fin b.val.vertices → ℕ → Floer.SphereAutomorphism) : Prop :=
  ∃ k, ∃ h : ∀ m, (P (t m)).endCount = k,
    ∃ assignment : Fin k ≃ UnmatchedEnd D J P b,
      ∀ i, (∀ m, (P (t m)).ends (Fin.cast (h m).symm i) =
        ((b.val.component (assignment i).val.1).ends D J P).get (assignment i).val.2) ∧
        ∃ q, (b.val.component (assignment i).val.1).endPoint D J P (assignment i).val.2.val =
          some q ∧ Tendsto (fun m ↦ (r (assignment i).val.1 m).symm
            ((P (t m)).puncture (Fin.cast (h m).symm i) : OnePoint ℂ)) atTop (𝓝 q)

/-- Component smooth locus in all spherical source charts. -/
def surfaceFullLocus {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ)
    (v : Fin b.val.vertices) : Set (OnePoint ℂ) :=
  {w | w ∈ (b.val.component v).source D J P ∧
    ∀ e p q, b.val.link e = .node p q →
      (b.val.first e = v → w ≠ p) ∧ (b.val.second e = v → w ≠ q)}

/-- Actual evaluation constraints survive on their unique limiting components,
with convergence of the source marks and their cycle/correspondence values. -/
def ConstraintsConverge {χ : ℤ} (b : SurfaceBuilding (T := T) D J P χ)
    (t : ℕ → A) (r : Fin b.val.vertices → ℕ → Floer.SphereAutomorphism) : Prop :=
  ∃ k, ∃ h : ∀ m, (P (t m)).constraintCount = k,
    ∃ assignment : Fin k ≃
      (Σ v : Fin b.val.vertices, Fin ((b.val.component v).constraintPoints D J P).length),
      (∀ v, ((b.val.component v).constraintPoints D J P).length =
        ((b.val.component v).constraintValues D J P).length) ∧
      ∀ i, Tendsto (fun m ↦ (r (assignment i).1 m).symm
        ((P (t m)).constraintPoint (Fin.cast (h m).symm i) : OnePoint ℂ)) atTop
        (𝓝 (((b.val.component (assignment i).1).constraintPoints D J P).get
          (assignment i).2 : OnePoint ℂ)) ∧
        ∃ j : Fin ((b.val.component (assignment i).1).constraintValues D J P).length,
          j.val = (assignment i).2.val ∧
          Tendsto (fun m ↦ (P (t m)).constraintValue (Fin.cast (h m).symm i)) atTop
            (𝓝 (((b.val.component (assignment i).1).constraintValues D J P).get j))

/-- Full decorated Gromov convergence. Rescalings are genuine holomorphic automorphisms;
all derivatives are taken on the full smooth locus, never just on a test compact set. -/
def SurfaceConverges {χ : ℤ} (t : ℕ → A)
    (u : ∀ m, (P (t m)).Solutions (form := form) (L := L))
    (b : SurfaceBuilding (T := T) D J P χ) : Prop :=
  Tendsto (parameter ∘ t) atTop (𝓝 b.val.parameter) ∧
  ∃ r : Fin b.val.vertices → ℕ → Floer.SphereAutomorphism,
    (∀ v, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val 0) (u m).val)
      ((b.val.component v).map D J P) (r v) (surfaceFullLocus D J P b v)) ∧
    (∀ v (K : Set (OnePoint ℂ)), IsCompact K → K ⊆ surfaceFullLocus D J P b v →
      ∀ᶠ m in atTop, MapsTo (r v m) K
        ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (P (t m)).surface)) ∧
    (∀ v K, IsCompact K → K ⊆ surfaceBuildingLocus D J P b v →
      (∀ᶠ m in atTop, ∀ w ∈ K, (r v m) (w : OnePoint ℂ) ∈
        (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (P (t m)).surface) ∧
      ∀ y : M, (∀ w ∈ K, (b.val.component v).map D J P (w : OnePoint ℂ) ∈
        (extChartAt I y).source) → ∀ k,
        TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k
          (fun w : ℂ ↦ extChartAt I y ((u m).val (((r v m) (w : OnePoint ℂ)).elim 0 id)))
          (surfaceBuildingLocus D J P b v))
          (iteratedFDerivWithin ℝ k (fun w : ℂ ↦
            extChartAt I y ((b.val.component v).map D J P (w : OnePoint ℂ)))
            (surfaceBuildingLocus D J P b v)) atTop K) ∧
    (∀ e p q, b.val.link e = .node p q →
      (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
        ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop, MapsTo
          ((r (b.val.first e) m).symm ∘ r (b.val.second e) m) K U) ∧
      (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {p}ᶜ →
        ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop, MapsTo
          ((r (b.val.second e) m).symm ∘ r (b.val.first e) m) K U)) ∧
    (∀ v a K, IsCompact K → K ⊆ surfaceBuildingLocus D J P b v →
      (∀ w ∈ K, (w : OnePoint ℂ) ∈ (b.val.component v).side D J P a) →
      ∀ᶠ m in atTop, ∀ w ∈ K,
        (((r v m) (w : OnePoint ℂ)).elim 0 id) ∈ (P (t m)).side a) ∧
    MarksConverge D J P b (fun m ↦ (P (t m)).boundaryMarks)
      (freeComponentMarks D J P b (SurfaceComponent.boundaryMarks D J P)) r ∧
    MarksConverge D J P b (fun m ↦ (P (t m)).interiorMarks)
      (freeComponentMarks D J P b (SurfaceComponent.interiorMarks D J P)) r ∧
    EndsConverge D J P b t r ∧ ConstraintsConverge D J P b t r ∧
    (∀ v, EquationConverges
      (fun m z w x ↦ w.re * (P (t m)).hamiltonianReal z x +
        w.im * (P (t m)).hamiltonianImag z x)
      (fun m z ↦ ((P (t m)).complexStructure z).toEndomorphism)
      ((b.val.component v).oneForm D J P)
      (fun z ↦ (b.val.component v).structure D J P (z : OnePoint ℂ))
      (r v) (surfaceBuildingLocus D J P b v)) ∧
    (∀ e i j, b.val.link e = .breaking i j → ∃ p q,
      (b.val.component (b.val.first e)).endPoint D J P i = some p ∧
      (b.val.component (b.val.second e)).endPoint D J P j = some q ∧
      (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
        ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop, MapsTo
          ((r (b.val.first e) m).symm ∘ r (b.val.second e) m) K U) ∧
      (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {p}ᶜ →
        ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop, MapsTo
          ((r (b.val.second e) m).symm ∘ r (b.val.first e) m) K U)) ∧
    Tendsto (fun m ↦ surfaceEnergy P (t m) (u m)) atTop (𝓝 (b.energy D J P)) ∧
    (∀ᶠ m in atTop, classOf (t m) (Quotient.mk _ (u m)) = b.class D J P classOf)

/-- Across-class extraction for the entire actual decorated family. -/
def SurfaceExtractionAcceptance (χ : ℤ)
    (admissible : Set (Σ a, SurfaceModuli (form := form) (L := L) (P a))) : Prop :=
  ComponentSystemRealization D J P ∧
  (∀ t, SurfaceClassRealization (form := form) (L := L) (P t) (classOf t)) ∧
    ∀ (t : ℕ → A) (u : ∀ m, (P (t m)).Solutions (form := form) (L := L)) (bound : ℝ),
      (∀ m, ⟨t m, Quotient.mk _ (u m)⟩ ∈ admissible ∧
        surfaceEnergy P (t m) (u m) ≤ bound) →
      ∃ (sub : ℕ → ℕ) (b : SurfaceBuilding (T := T) D J P χ), StrictMono sub ∧
        SurfaceConverges D J P classOf parameter (t ∘ sub) (fun m ↦ u (sub m)) b

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {A T : Type} [TopologicalSpace A] [TopologicalSpace T]
  (P : A → SurfaceProblem (I := I) (M := M) (O := O))
  (classOf : ∀ t, SurfaceModuli (form := form) (L := L) (P t) → RelativeClass L)
  (parameter : A → T)
  (χ : ℤ)

/-- Actual graph isomorphisms and component reparametrizations, preserving all nodes. -/
def SurfaceBuildingReparametrizes (b c : SurfaceBuilding (T := T) D J P χ) : Prop :=
  ∃ (v : Fin b.val.vertices ≃ Fin c.val.vertices)
    (e : Fin b.val.nodes ≃ Fin c.val.nodes)
    (r : Fin b.val.vertices → Floer.SphereAutomorphism),
    b.val.parameter = c.val.parameter ∧
    (∀ i, v (b.val.first i) = c.val.first (e i) ∧
      v (b.val.second i) = c.val.second (e i) ∧
      b.val.interiorNode i = c.val.interiorNode (e i)) ∧
    (∀ i, (r i) '' (b.val.component i).source D J P =
      (c.val.component (v i)).source D J P) ∧
    (∀ i w, w ∈ (b.val.component i).source D J P →
      (b.val.component i).map D J P w = (c.val.component (v i)).map D J P (r i w)) ∧
    (∀ i a, (r i) '' (b.val.component i).side D J P a =
      (c.val.component (v i)).side D J P a) ∧
    (∀ i, (b.val.component i).ends D J P = (c.val.component (v i)).ends D J P ∧
      (freeComponentMarks D J P b (SurfaceComponent.boundaryMarks D J P) i).map
        (fun z ↦ r i (z : OnePoint ℂ)) =
        (freeComponentMarks D J P c (SurfaceComponent.boundaryMarks D J P) (v i)).map
          (fun z ↦ (z : OnePoint ℂ))) ∧
    (∀ i, (freeComponentMarks D J P b (SurfaceComponent.interiorMarks D J P) i).map
      (fun z ↦ r i (z : OnePoint ℂ)) =
        (freeComponentMarks D J P c (SurfaceComponent.interiorMarks D J P) (v i)).map
          (fun z ↦ (z : OnePoint ℂ))) ∧
    (∀ i j p, (b.val.component i).endPoint D J P j = some p →
      ∃ q, (c.val.component (v i)).endPoint D J P j = some q ∧ r i p = q) ∧
    (∀ i, ((b.val.component i).constraintPoints D J P).map
      (fun z ↦ r i (z : OnePoint ℂ)) =
        ((c.val.component (v i)).constraintPoints D J P).map (fun z ↦ (z : OnePoint ℂ)) ∧
      (b.val.component i).constraintValues D J P = (c.val.component (v i)).constraintValues D J P) ∧
    (∀ i (z : ℂ), (z : OnePoint ℂ) ∈ (b.val.component i).source D J P → ∀ w x,
      let φ := fun z : ℂ ↦ ((r i) (z : OnePoint ℂ)).elim 0 id
      (b.val.component i).oneForm D J P z w x =
        (c.val.component (v i)).oneForm D J P (φ z) (fderiv ℝ φ z w) x ∧
      (b.val.component i).structure D J P (z : OnePoint ℂ) x =
        (c.val.component (v i)).structure D J P (r i (z : OnePoint ℂ)) x) ∧
    (∀ i, match b.val.link i, c.val.link (e i) with
      | .node p q, .node p' q' => r (b.val.first i) p = p' ∧ r (b.val.second i) q = q'
      | .breaking a b, .breaking a' b' => a = a' ∧ b = b'
      | _, _ => False) ∧
    b.energy D J P = c.energy D J P ∧ b.class D J P classOf = c.class D J P classOf

/-- Full decorated building carrier modulo actual graph reparametrizations. -/
abbrev SurfaceLimit := Quotient
  (Relation.EqvGen.setoid (SurfaceBuildingReparametrizes (T := T) D J P classOf χ))

/-- The prescribed convergence in the full graph carrier. -/
def SurfaceLimitConverges (t : ℕ → A)
    (u : ∀ m, (P (t m)).Solutions (form := form) (L := L))
    (b : SurfaceLimit (T := T) D J P classOf χ) : Prop :=
  ∃ c : SurfaceBuilding (T := T) D J P χ, Quotient.mk _ c = b ∧
    SurfaceConverges D J P classOf parameter t u c

/-- A compactification must exhaust all full graph limits modulo the actual relation,
and use its native sequential convergence. Recovery and uniqueness are genuine collars. -/
def SurfaceCompactificationAcceptance {S Face C : Type}
    [TopologicalSpace S] (native : S → Σ t, (P t).Solutions (form := form) (L := L))
    (inside : S → C) (boundary : Face → C)
    (full : C → SurfaceLimit (T := T) D J P classOf χ)
    (classOn : S → RelativeClass L) (faceClass : Face → RelativeClass L) : Prop :=
  Injective inside ∧ Injective boundary ∧ Injective full ∧
    (∀ s, classOn s = classOf (native s).1 (Quotient.mk _ (native s).2)) ∧
    ∃ top : TopologicalSpace C, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) C, letI := charts
        CompactSpace C ∧ T2Space C ∧ FirstCountableTopology C ∧
        IsOpenEmbedding inside ∧ DenseRange inside ∧
        (𝓡∂ 1).boundary C = range boundary ∧
        (∀ seq b, Tendsto (inside ∘ seq) atTop (𝓝 b) ↔
          SurfaceLimitConverges D J P classOf parameter χ (fun m ↦ (native (seq m)).1)
            (fun m ↦ (native (seq m)).2) (full b)) ∧
        (∀ t u b, SurfaceLimitConverges D J P classOf parameter χ t u b →
          (∃ seq : ℕ → S, ∀ m, native (seq m) = ⟨t m, u m⟩) →
          (∃ c : C, full c = b) ∧
          (0 < b.out.val.nodes → ∃ f : Face, full (boundary f) = b)) ∧
        (∀ f, ∃ t u, SurfaceLimitConverges D J P classOf parameter χ t u (full (boundary f))) ∧
        ∀ f, NativeInterface.EndGluingAcceptance
          (fun seq b ↦ SurfaceLimitConverges D J P classOf parameter χ
            (fun m ↦ (native (seq m)).1) (fun m ↦ (native (seq m)).2) b)
          classOn (fun b ↦ (b.out.class D J P classOf)) (full (boundary f)) ∧
          (full (boundary f)).out.class D J P classOf = faceClass f

end JainFirst.NativeInterface.V2
