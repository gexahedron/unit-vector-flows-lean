module

public import JainFirst.Floer.V5.Counts
import all JainFirst.Floer.V5.Counts
import all JainFirst.Floer.PolygonFilling
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V5.Geometry

/-!
# A native realization obligation for the hybrid counts

The presentation in `Counts` is not allowed to choose a subset of geometric solutions.
Here an explicit rooted planar tree carries continuous disc maps, finite gradient edges
and external half-trajectories. Its equations are the unperturbed Cauchy--Riemann equation
and the prescribed vector-field ODE. Classes are assembled from the actual component maps
and labelled flow paths. Rigid means every isolated orbit of these solutions.

This is an interface, not a construction of regular moduli. Finiteness, class invariance
under reparametrization and the class-preserving realization of a count presentation remain
open. Compactification, Fredholm theory and hybrid gluing are needed to establish those
premises and the boundary identities; no such theorem is stored in a data structure.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- A finite ordered domain tree. Validity, including its canonical ordering, is separate. -/
structure TreedShape (n : ℕ) where
  /-- There is one more vertex than this number; vertex zero is the root. -/
  extraVertices : ℕ
  /-- The number of input ports at each vertex. -/
  arity : Fin (extraVertices + 1) → ℕ
  /-- Each local object is read from the global object path. -/
  position : ∀ v, Fin (arity v + 1) → Fin (n + 1)
  /-- The parent input port, absent only at the root. -/
  parent : Fin (extraVertices + 1) → Option (Σ v, Fin (arity v))
  /-- The ordered input port for each global input. -/
  leaf : Fin n → Σ v, Fin (arity v)
  /-- Addresses fix the depth-first ordering and eliminate vertex-numbering multiplicities. -/
  address : Fin (extraVertices + 1) → List ℕ

/-- A port includes the output (index zero) and all inputs of a component. -/
abbrev TreedShape.Port {n : ℕ} (S : TreedShape n) := Σ v, Fin (S.arity v + 1)

/-- The left endpoint object at a local output or input. -/
def TreedShape.left {n : ℕ} (S : TreedShape n) (X : Fin (n + 1) → Option V2.Label)
    (p : S.Port) : Option V2.Label :=
  X (S.position p.1 ⟨p.2.val - 1, by omega⟩)

/-- The right endpoint object at a local output or input. -/
def TreedShape.right {n : ℕ} (S : TreedShape n) (X : Fin (n + 1) → Option V2.Label)
    (p : S.Port) : Option V2.Label :=
  if p.2 = 0 then X (S.position p.1 (Fin.last _)) else X (S.position p.1 p.2)

/-- Outputs and external inputs carry flow edges; glued parent inputs do not. -/
def TreedShape.Used {n : ℕ} (S : TreedShape n) (p : S.Port) : Prop :=
  p.2 = 0 ∨ ∃ k i, S.leaf k = ⟨p.1, i⟩ ∧ p.2 = i.succ

/-- The tree is connected, acyclic, planar and has exactly the specified external inputs. -/
def TreedShape.Valid {n : ℕ} (S : TreedShape n) : Prop :=
  S.parent 0 = none ∧ S.address 0 = [] ∧
  S.position 0 0 = 0 ∧ S.position 0 (Fin.last _) = Fin.last n ∧
  (∀ v, Monotone (S.position v)) ∧
  (∀ v, v ≠ 0 → ∃ w i, S.parent v = some ⟨w, i⟩ ∧ w < v ∧
    S.address v = S.address w ++ [i.val] ∧
    S.position v 0 = S.position w i.castSucc ∧
    S.position v (Fin.last _) = S.position w i.succ) ∧
  (∀ v w p, S.parent v = some p → S.parent w = some p → v = w) ∧
  (∀ v w, v < w → List.Lex (· < ·) (S.address v) (S.address w)) ∧
  Injective S.leaf ∧
  (∀ p, (∀ v, S.parent v ≠ some p) ↔ ∃ k, S.leaf k = p) ∧
  ∀ k, S.position (S.leaf k).1 (S.leaf k).2.castSucc = k.castSucc ∧
    S.position (S.leaf k).1 (S.leaf k).2.succ = k.succ

/-- Vector fields are auxiliary data, shared by all configurations of a domain type. -/
structure FlowData where
  /-- Edge-dependent, possibly time-dependent Morse vector fields. -/
  vector : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port),
    ℝ → (a : braneSpace V E (V2.decoration (S.left X p))) →
      TangentSpace (braneModel V E
        (V2.decoration (S.left X p))) a
  /-- The pure Morse differential has no disc component. -/
  pure : ∀ X : Option V2.Label,
    (a : braneSpace V E (V2.decoration X)) →
      TangentSpace (braneModel V E (V2.decoration X)) a

/-- Coordinate data of one tree, before its differential equations are imposed. -/
structure TreedMap {n : ℕ} (X : Fin (n + 1) → Option V2.Label) where
  /-- The domain combinatorics. -/
  shape : TreedShape n
  /-- Marked domains of the disc components. -/
  domain : ∀ v, PolygonDomain (shape.arity v)
  /-- Actual continuous maps, including all transverse corner limits. -/
  map : Fin (shape.extraVertices + 1) → C(closedDisc, Dart E → UnitSphere)
  /-- Compactified oriented paths from the root towards the inputs. -/
  path : shape.Port → C(ChordInterval, Dart E → UnitSphere)
  /-- The corresponding trajectories in the actual smooth parameter manifolds. -/
  trajectory : ∀ p : shape.Port, C(ℝ,
    braneSpace V E (V2.decoration (shape.left X p)))
  /-- Finite lengths are used only at internal outgoing Morse edges. -/
  length : shape.Port → ℝ

/-- Extend a continuous closed-disc map solely to read its derivatives on the disc. -/
def closedExtension (u : C(closedDisc, Dart E → UnitSphere)) (z : ℂ) := by
  classical
  exact if hz : z ∈ closedDisc then u ⟨z, hz⟩ else u ⟨0, by simp [closedDisc]⟩

/-- The closed boundary arc preceding a marked point. -/
def standardSide {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :=
  boundaryArc (if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
    else d.angle ⟨i.val - 1, by omega⟩) (d.angle i)

/-- Read an actual corner or boundary marked point. -/
def TreedMap.mark {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (p : u.shape.Port) :=
  u.map p.1 ⟨(u.domain p.1).puncture p.2,
    sphere_subset_closedBall ((u.domain p.1).puncture_mem_discBoundary p.2)⟩

variable (F : FlowData (V := V) (E := E))

/-- Closed side arcs retain their actual decorated boundary supports, including endpoints. -/
def TreedOnSides {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (u : TreedMap (V := V) (E := E) X) : Prop :=
  ∀ v i t, u.map v (boundaryInclusion (standardSide (u.domain v) i t)) ∈
    decoratedLabels G g (FloerGeometry.sideLabels (X ∘ u.shape.position v) i)

/-- All native equations, incidence conditions and external generator constraints.
Finite internal edges join only equal geometric supports. Same-support vertices therefore
are pearls at `J₀` when `PearlSelf` holds. No Hamiltonian term enters any equation. -/
def IsTreedSolution {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : TreedMap (V := V) (E := E) X) : Prop :=
  u.shape.Valid ∧ TreedOnSides (G := G) (g := g) X u ∧
  (∀ v, let d := u.domain v
    let Y := X ∘ u.shape.position v
    let f := closedExtension (u.map v)
    ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ f d.surface ∧
    (∀ w ∈ openDisc, (D.polygonData _ Y d).derivative f w Complex.I =
      (D.polygonData _ Y d).complexStructure w (f w)
        ((D.polygonData _ Y d).derivative f w 1)) ∧
    IntegrableOn ((D.polygonData _ Y d).energyDensity f) openDisc ∧
    ((∀ a b : closedDisc, u.map v a = u.map v b) → 2 ≤ u.shape.arity v)) ∧
  (∀ p t, u.path p t ∈ decoratedLabels G g (u.shape.left X p) ∩
    decoratedLabels G g (u.shape.right X p)) ∧
  (∀ p, (p.2 ≠ 0 ∨ p.1 = 0) → u.length p = 0) ∧
  (∀ p, ¬ u.shape.Used p → ∀ t, u.path p t = u.mark p) ∧
  (∀ p, u.shape.Used p →
    V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) →
    ContMDiff 𝓘(ℝ) (braneModel V E
      (V2.decoration (u.shape.left X p))) ∞ (u.trajectory p) ∧
    ∀ s, mfderiv 𝓘(ℝ) (braneModel V E
      (V2.decoration (u.shape.left X p))) (u.trajectory p) s 1 =
        F.vector n X u.shape p s (u.trajectory p s)) ∧
  (∀ v w i, u.shape.parent v = some ⟨w, i⟩ →
    let p : u.shape.Port := ⟨v, 0⟩;
    V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) ∧
    0 < u.length p ∧ u.path p 0 = u.mark ⟨w, i.succ⟩ ∧ u.path p 1 = u.mark p ∧
    ∀ t : ChordInterval, u.path p t = placedParam G φ g _
      (u.trajectory p (u.length p * (t : ℝ)))) ∧
  (let p : u.shape.Port := ⟨0, 0⟩;
    u.path p 0 = generatorPoint G φ g D.morse z ∧ u.path p 1 = u.mark p ∧
    ∀ t : ChordInterval, (t : ℝ) ≠ 0 →
      (V2.decoration (X 0) = V2.decoration (X (Fin.last n)) →
        u.path p t = placedParam G φ g _ (u.trajectory p (1 - (t : ℝ)⁻¹))) ∧
      (V2.decoration (X 0) ≠ V2.decoration (X (Fin.last n)) →
        u.path p t = generatorPoint G φ g D.morse z)) ∧
  ∀ k, let p : u.shape.Port := ⟨(u.shape.leaf k).1, (u.shape.leaf k).2.succ⟩;
    u.path p 0 = u.mark p ∧ u.path p 1 = generatorPoint G φ g D.morse (x k) ∧
    ∀ t : ChordInterval, (t : ℝ) ≠ 1 →
      (V2.decoration (X k.castSucc) = V2.decoration (X k.succ) →
        u.path p t = placedParam G φ g _ (u.trajectory p ((1 - (t : ℝ))⁻¹ - 1))) ∧
      (V2.decoration (X k.castSucc) ≠ V2.decoration (X k.succ) →
        u.path p t = generatorPoint G φ g D.morse (x k))

/-- Pure Morse trajectories are included in the unary operation. -/
structure PureMap (X Y : Option V2.Label) where
  /-- The actual parameterized trajectory. -/
  trajectory : C(ℝ, braneSpace V E (V2.decoration X))
  /-- Its continuous compactification, retaining the full labelled side path. -/
  path : C(ChordInterval, Dart E → UnitSphere)

/-- The pure Morse equation and the two critical limits. -/
def IsPureSolution (X Y : Option V2.Label) (x z : D.Generators X Y)
    (u : PureMap (V := V) (E := E) X Y) : Prop :=
  V2.decoration X = V2.decoration Y ∧
  ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration X)) ∞ u.trajectory ∧
  (∀ s, mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration X))
    u.trajectory s 1 = F.pure X (u.trajectory s)) ∧
  (∀ t, u.path t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y) ∧
  u.path 0 = generatorPoint G φ g D.morse z ∧
  u.path 1 = generatorPoint G φ g D.morse x ∧
  (∀ t : ChordInterval, (t : ℝ) ∈ Ioo 0 1 →
    u.path t = placedParam G φ g _
      (u.trajectory (Real.log ((t : ℝ) / (1 - (t : ℝ)))))) ∧
  ∃ s t, u.trajectory s ≠ u.trajectory t

/-- An oriented flow path contributes its two actual labelled sides to the cone class. -/
def flowClass (X Y : Option V2.Label) (p : C(ChordInterval, Dart E → UnitSphere))
    (h : ∀ t, p t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y) :
    HybridClass (G := G) (g := g) := by
  let a : C(ChordInterval, decoratedLabels G g X) :=
    ⟨fun t ↦ ⟨p t, (h t).1⟩, p.continuous.subtype_mk _⟩
  let b : C(ChordInterval, decoratedLabels G g Y) :=
    ⟨fun t ↦ ⟨p t, (h t).2⟩, p.continuous.subtype_mk _⟩
  exact PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g) 0
    (PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) Y 1
      (simplexChain (b.comp orientedEdge)) -
      PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) X 1
        (simplexChain (a.comp orientedEdge)))

/-- The integral class of a treed solution is read from its actual discs and paths. -/
def treeClass {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : {u : TreedMap (V := V) (E := E) X // IsTreedSolution D φ F X x z u}) :
    HybridClass (G := G) (g := g) := by
  classical
  let v := u.val
  let hside := u.property.2.1
  let side (a : Fin (v.shape.extraVertices + 1)) (i : Fin (v.shape.arity a + 1)) :
      C(ChordInterval, decoratedLabels G g
        (FloerGeometry.sideLabels (X ∘ v.shape.position a) i)) :=
    ⟨fun t ↦ ⟨v.map a (boundaryInclusion (standardSide (v.domain a) i t)), hside a i t⟩,
      ((v.map a).continuous.comp (boundaryInclusion.continuous.comp
        (standardSide (v.domain a) i).continuous)).subtype_mk _⟩
  exact (∑ a, PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g)
    (∑ i, simplexChain ((v.map a).comp (boundarySector (standardSide (v.domain a) i))))
    (∑ i, PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)
      (FloerGeometry.sideLabels (X ∘ v.shape.position a) i) 1
        (simplexChain ((side a i).comp orientedEdge)))) +
    ∑ p : v.shape.Port, if v.shape.Used p then
      flowClass (G := G) (g := g) (v.shape.left X p) (v.shape.right X p)
        (v.path p) (u.property.2.2.2.1 p) else 0

/-- Tree configurations before taking conformal reparametrizations. -/
abbrev TreeConfiguration {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  {u : TreedMap (V := V) (E := E) X // IsTreedSolution D φ F X x z u}

/-- All native solutions; the disc-free Morse trajectory appears precisely in arity one. -/
abbrev NativeConfiguration : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (_x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (_z : D.Generators (X 0) (X (Fin.last n))), Type
  | 0, X, x, z => TreeConfiguration D φ F X x z
  | 1, X, x, z => TreeConfiguration D φ F X x z ⊕
      {u : PureMap (V := V) (E := E) (X 0) (X 1) //
        IsPureSolution D φ F _ _ (x 0) z u}
  | _ + 2, X, x, z => TreeConfiguration D φ F X x z

/-- The topology of domain types is discrete. -/
instance {n : ℕ} : TopologicalSpace (TreedShape n) := ⊥

/-- Uniform convergence of component maps and paths, and convergence of angles and lengths.
Unused off-interval trajectory extensions carry no additional topology. -/
instance {n : ℕ} {X : Fin (n + 1) → Option V2.Label} :
    TopologicalSpace (TreedMap (V := V) (E := E) X) :=
  .induced (fun u ↦ (⟨u.shape, ((fun a ↦ (u.domain a).angle), u.map, u.path, u.length)⟩ :
    Σ S : TreedShape n, (∀ a, Fin (S.arity a + 1) → ℝ) ×
      (Fin (S.extraVertices + 1) → C(closedDisc, Dart E → UnitSphere)) ×
      (S.Port → C(ChordInterval, Dart E → UnitSphere)) × (S.Port → ℝ))) inferInstance

/-- Pure trajectories carry uniform convergence of their continuous compactifications. -/
instance {X Y : Option V2.Label} :
    TopologicalSpace (PureMap (V := V) (E := E) X Y) :=
  .induced PureMap.path inferInstance

/-- The native topology is fixed before choosing isolated points or finite presentations. -/
instance nativeTopology (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    TopologicalSpace (NativeConfiguration D φ F n X x z) := by
  cases n with
  | zero => unfold NativeConfiguration; infer_instance
  | succ n => cases n with
    | zero => unfold NativeConfiguration; infer_instance
    | succ n => unfold NativeConfiguration; infer_instance

/-- The integral class of every native solution, including pure local-system trajectories. -/
def nativeClass : ∀ n X x z, NativeConfiguration D φ F n X x z →
    HybridClass (G := G) (g := g)
  | 1, _, _, _, .inl u => treeClass D φ F u
  | 1, X, _, _, .inr u => flowClass (X 0) (X 1) u.val.path u.property.2.2.2.1
  | 0, _, _, _, u => treeClass D φ F u
  | _ + 2, _, _, _, u => treeClass D φ F u

/-- Actual componentwise conformal changes, with the same oriented gradient paths. -/
def treeReparametrized {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u v : TreeConfiguration D φ F X x z) : Prop :=
  ∃ h : u.val.shape = v.val.shape,
    let ev := Equiv.cast (congrArg (fun S : TreedShape n ↦ Fin (S.extraVertices + 1)) h)
    let ep := Equiv.cast (congrArg TreedShape.Port h)
    (∀ a, ∃ f : DiscAutomorphism,
      (∀ i j, i.val = j.val → f.toFun ((u.val.domain a).puncture i) =
        (v.val.domain (ev a)).puncture j) ∧
      ∀ w : closedDisc, u.val.map a w = v.val.map (ev a)
        ⟨f.toFun w, f.mapsTo_closed w.property⟩) ∧
    ∀ p, u.val.shape.Used p →
      u.val.path p = v.val.path (ep p) ∧ u.val.length p = v.val.length (ep p)

/-- Reparametrization of discs and translation of pure autonomous Morse trajectories. -/
def nativeReparametrized : ∀ n X x z, NativeConfiguration D φ F n X x z →
    NativeConfiguration D φ F n X x z → Prop
  | 1, _, _, _, .inl u, .inl v => treeReparametrized D φ F u v
  | 1, _, _, _, .inr u, .inr v =>
      ∃ a : ℝ, ∀ s, u.val.trajectory s = v.val.trajectory (s + a)
  | 1, _, _, _, _, _ => False
  | 0, _, _, _, u, v => treeReparametrized D φ F u v
  | _ + 2, _, _, _, u, v => treeReparametrized D φ F u v

/-- Class invariance is a separate open obligation, so classwise quotients cannot split an
orbit to adjust a count. The total count includes every isolated orbit. -/
def ClassInvariant : Prop :=
  ∀ n X x z u v, nativeReparametrized D φ F n X x z u v →
    nativeClass D φ F n X x z u = nativeClass D φ F n X x z v

/-- The classwise native orbit relation, using the equivalence closure of reparametrization. -/
def nativeSetoid (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    Setoid (NativeConfiguration D φ F n X x z) :=
  (Relation.EqvGen.setoid (nativeReparametrized D φ F n X x z)) ⊓
    (Setoid.ker (nativeClass D φ F n X x z))

/-- The full native moduli space, with its quotient topology. -/
abbrev NativeModuli (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) := Quotient (nativeSetoid D φ F n X x z)

/-- Read the class of the entire native orbit. -/
def nativeModuliClass (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    NativeModuli D φ F n X x z → HybridClass (G := G) (g := g) :=
  Quotient.lift (nativeClass D φ F n X x z) (fun _ _ h ↦ h.2)

/-- Every isolated native orbit is counted, with no regularity-based selection. -/
abbrev NativeRigid (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  {u : NativeModuli D φ F n X x z // IsOpen ({u} : Set (NativeModuli D φ F n X x z))}

/-- The count presentation must cover all native rigid orbits and retain their actual class.
Construction of these equivalences is open, as are native regularity and compactness. -/
def NativeCounts (P : CountPresentation D) : Prop :=
  ClassInvariant D φ F ∧ ∀ n X x z,
    ∃ e : P.rigid n X x z ≃ NativeRigid D φ F (n + 1) X x z,
      ∀ u, P.relClass n X x z u = nativeModuliClass D φ F (n + 1) X x z (e u).val

end JainFirst.Floer.V5
