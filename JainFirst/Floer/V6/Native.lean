module

public import JainFirst.Floer.V6.Counts
public import JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V6.Counts
import all JainFirst.Floer.GeometricCounts

/-!
# Native positive trees with boundary-node bubbles

The raw tree, path and domain coordinates are reused from V5.1. Equations use the
four actual V6 supports and the interior Hamiltonian. Every disc vertex has positive
arity: an unmarked nullary disc is never a flow-attached input. Its appearance in a
compactification is a boundary node, whose analysis is an OPEN ledger card.

The auxiliary interior-marked sector, including σ⁰, is a separate OPEN construction;
it is not supplied by these unmarked trees. `NativeCounts` covers every isolated orbit,
not a selected regular subset. The full negative-index and boundary theorems are not
claimed here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace JainFirst.Floer.V6

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : DoubleTilt E} (D : Geometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- The interior Hamiltonian changes the equation, while its ends remain fixed. -/
def polygonData (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    PolygonData d (sphereProductForm (Dart E)) where
  hamiltonianReal := K.realPart n X d
  hamiltonianImag := K.imagPart n X d
  smoothReal := K.smoothReal n X d
  smoothImag := K.smoothImag n X d
  complexStructure := (D.polygon n X d).complexStructure
  smoothStructure := (D.polygon n X d).smoothStructure
  compatible := (D.polygon n X d).compatible
  endChart := (D.polygon n X d).endChart
  separatedEnds := (D.polygon n X d).separatedEnds

/-- Every side lies on its actual V6 support, including its limiting corners. -/
def TreedOnSides {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (u : TreedMap (V := V) (E := E) X) : Prop :=
  ∀ v i t, u.map v (boundaryInclusion (standardSide (u.domain v) i t)) ∈
    labels G g (FloerGeometry.sideLabels (X ∘ u.shape.position v) i)

/-- The pure Morse equation and the two critical limits. -/
def IsPureSolution (X Y : Option V2.Label) (x z : D.Generators X Y)
    (u : PureMap (V := V) (E := E) X Y) : Prop :=
  X = Y ∧
  ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration X)) ∞ u.trajectory ∧
  (∀ s, mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration X))
    u.trajectory s 1 = F.pure X (u.trajectory s)) ∧
  (∀ t, u.path t ∈ labels G g X ∩ labels G g Y) ∧
  u.path 0 = V6.generatorPoint G φ g D.morse z ∧
  u.path 1 = V6.generatorPoint G φ g D.morse x ∧
  (∀ t : ChordInterval, (t : ℝ) ∈ Ioo 0 1 →
    u.path t = parameter G φ g X
      (u.trajectory (Real.log ((t : ℝ) / (1 - (t : ℝ)))))) ∧
  ∃ s t, u.trajectory s ≠ u.trajectory t

/-- An oriented flow path contributes its two actual labelled sides to the cone class. -/
def flowClass (X Y : Option V2.Label) (p : C(ChordInterval, Dart E → UnitSphere))
    (h : ∀ t, p t ∈ labels G g X ∩ labels G g Y) :
    CountClass (G := G) (g := g) := by
  let a : C(ChordInterval, labels G g X) :=
    ⟨fun t ↦ ⟨p t, (h t).1⟩, p.continuous.subtype_mk _⟩
  let b : C(ChordInterval, labels G g Y) :=
    ⟨fun t ↦ ⟨p t, (h t).2⟩, p.continuous.subtype_mk _⟩
  exact PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
    (labels G g) 0
    (PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (labels G g) Y 1
      (simplexChain (b.comp orientedEdge)) -
      PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (labels G g) X 1
        (simplexChain (a.comp orientedEdge)))

/-- All native equations, incidence conditions and external generator constraints.
Finite internal edges join only equal geometric supports. Same-support vertices therefore
are pearls at `J₀` when `PearlSelf` holds. The interior Hamiltonian enters the actual
perturbed derivative. -/
def IsTreedSolution {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : TreedMap (V := V) (E := E) X) : Prop :=
  u.shape.Valid ∧ TreedOnSides (G := G) (g := g) X u ∧
  (∀ v, let d := u.domain v
    let Y := X ∘ u.shape.position v
    let f := closedExtension (u.map v)
    ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ f d.surface ∧
    (∀ w ∈ openDisc, (polygonData D K _ Y d).derivative f w Complex.I =
      (polygonData D K _ Y d).complexStructure w (f w)
        ((polygonData D K _ Y d).derivative f w 1)) ∧
    IntegrableOn ((polygonData D K _ Y d).energyDensity f) openDisc ∧
    ((∀ a b : closedDisc, u.map v a = u.map v b) → 2 ≤ u.shape.arity v) ∧
    0 < u.shape.arity v) ∧
  (∀ p t, u.path p t ∈ labels G g (u.shape.left X p) ∩
    labels G g (u.shape.right X p)) ∧
  (∀ p, (p.2 ≠ 0 ∨ p.1 = 0) → u.length p = 0) ∧
  (∀ p, ¬ u.shape.Used p → ∀ t, u.path p t = u.mark p) ∧
  (∀ p, u.shape.Used p →
    u.shape.left X p = u.shape.right X p →
    ContMDiff 𝓘(ℝ) (braneModel V E
      (V2.decoration (u.shape.left X p))) ∞ (u.trajectory p) ∧
    ∀ s, mfderiv 𝓘(ℝ) (braneModel V E
      (V2.decoration (u.shape.left X p))) (u.trajectory p) s 1 =
        F.vector n X u.shape p s (u.trajectory p s)) ∧
  (∀ v w i, u.shape.parent v = some ⟨w, i⟩ →
    let p : u.shape.Port := ⟨v, 0⟩;
    u.shape.left X p = u.shape.right X p ∧
    0 < u.length p ∧ u.path p 0 = u.mark ⟨w, i.succ⟩ ∧ u.path p 1 = u.mark p ∧
    ∀ t : ChordInterval, u.path p t = parameter G φ g (u.shape.left X p)
      (u.trajectory p (u.length p * (t : ℝ)))) ∧
  (let p : u.shape.Port := ⟨0, 0⟩;
    u.path p 0 = V6.generatorPoint G φ g D.morse z ∧ u.path p 1 = u.mark p ∧
    ∀ t : ChordInterval, (t : ℝ) ≠ 0 →
      (X 0 = X (Fin.last n) →
        u.path p t = parameter G φ g (u.shape.left X p) (u.trajectory p (1 - (t : ℝ)⁻¹))) ∧
      (X 0 ≠ X (Fin.last n) →
        u.path p t = V6.generatorPoint G φ g D.morse z)) ∧
  ∀ k, let p : u.shape.Port := ⟨(u.shape.leaf k).1, (u.shape.leaf k).2.succ⟩;
    u.path p 0 = u.mark p ∧ u.path p 1 = V6.generatorPoint G φ g D.morse (x k) ∧
    ∀ t : ChordInterval, (t : ℝ) ≠ 1 →
      (X k.castSucc = X k.succ →
        u.path p t = parameter G φ g (u.shape.left X p) (u.trajectory p ((1 - (t : ℝ))⁻¹ - 1))) ∧
      (X k.castSucc ≠ X k.succ →
        u.path p t = V6.generatorPoint G φ g D.morse (x k))

/-- The integral class of a treed solution is read from its actual discs and paths. -/
def treeClass {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : {u : TreedMap (V := V) (E := E) X // IsTreedSolution D K φ F X x z u}) :
    CountClass (G := G) (g := g) := by
  classical
  let v := u.val
  let hside := u.property.2.1
  let side (a : Fin (v.shape.extraVertices + 1)) (i : Fin (v.shape.arity a + 1)) :
      C(ChordInterval, labels G g
        (FloerGeometry.sideLabels (X ∘ v.shape.position a) i)) :=
    ⟨fun t ↦ ⟨v.map a (boundaryInclusion (standardSide (v.domain a) i t)), hside a i t⟩,
      ((v.map a).continuous.comp (boundaryInclusion.continuous.comp
        (standardSide (v.domain a) i).continuous)).subtype_mk _⟩
  exact (∑ a, PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere))
    (labels G g)
    (∑ i, simplexChain ((v.map a).comp (boundarySector (standardSide (v.domain a) i))))
    (∑ i, PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (labels G g)
      (FloerGeometry.sideLabels (X ∘ v.shape.position a) i) 1
        (simplexChain ((side a i).comp orientedEdge)))) +
    ∑ p : v.shape.Port, if v.shape.Used p then
      flowClass (G := G) (g := g) (v.shape.left X p) (v.shape.right X p)
        (v.path p) (u.property.2.2.2.1 p) else 0

/-- Tree configurations before taking conformal reparametrizations. -/
abbrev TreeConfiguration {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  {u : TreedMap (V := V) (E := E) X // IsTreedSolution D K φ F X x z u}

/-- All native solutions; the disc-free Morse trajectory appears precisely in arity one. -/
abbrev NativeConfiguration : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (_x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (_z : D.Generators (X 0) (X (Fin.last n))), Type
  | 0, X, x, z => TreeConfiguration D K φ F X x z
  | 1, X, x, z => TreeConfiguration D K φ F X x z ⊕
      {u : PureMap (V := V) (E := E) (X 0) (X 1) //
        IsPureSolution D φ F _ _ (x 0) z u}
  | _ + 2, X, x, z => TreeConfiguration D K φ F X x z

/-- The native topology is fixed before choosing isolated points or finite presentations. -/
instance nativeTopology (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    TopologicalSpace (NativeConfiguration D K φ F n X x z) := by
  cases n with
  | zero => unfold NativeConfiguration; infer_instance
  | succ n => cases n with
    | zero => unfold NativeConfiguration; infer_instance
    | succ n => unfold NativeConfiguration; infer_instance

/-- The integral class of every native solution, including pure local-system trajectories. -/
def nativeClass : ∀ n X x z, NativeConfiguration D K φ F n X x z →
    CountClass (G := G) (g := g)
  | 1, _, _, _, .inl u => treeClass D K φ F u
  | 1, X, _, _, .inr u => flowClass (X 0) (X 1) u.val.path u.property.2.2.2.1
  | 0, _, _, _, u => treeClass D K φ F u
  | _ + 2, _, _, _, u => treeClass D K φ F u

/-- Actual componentwise conformal changes, with the same oriented gradient paths. -/
def treeReparametrized {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u v : TreeConfiguration D K φ F X x z) : Prop :=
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
def nativeReparametrized : ∀ n X x z, NativeConfiguration D K φ F n X x z →
    NativeConfiguration D K φ F n X x z → Prop
  | 1, _, _, _, .inl u, .inl v => treeReparametrized D K φ F u v
  | 1, _, _, _, .inr u, .inr v =>
      ∃ a : ℝ, ∀ s, u.val.trajectory s = v.val.trajectory (s + a)
  | 1, _, _, _, _, _ => False
  | 0, _, _, _, u, v => treeReparametrized D K φ F u v
  | _ + 2, _, _, _, u, v => treeReparametrized D K φ F u v

/-- Class invariance is a separate open obligation, so classwise quotients cannot split an
orbit to adjust a count. The total count includes every isolated orbit. -/
def ClassInvariant : Prop :=
  ∀ n X x z u v, nativeReparametrized D K φ F n X x z u v →
    nativeClass D K φ F n X x z u = nativeClass D K φ F n X x z v

/-- The classwise native orbit relation, using the equivalence closure of reparametrization. -/
def nativeSetoid (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    Setoid (NativeConfiguration D K φ F n X x z) :=
  (Relation.EqvGen.setoid (nativeReparametrized D K φ F n X x z)) ⊓
    (Setoid.ker (nativeClass D K φ F n X x z))

/-- The full native moduli space, with its quotient topology. -/
abbrev NativeModuli (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) := Quotient (nativeSetoid D K φ F n X x z)

/-- Read the class of the entire native orbit. -/
def nativeModuliClass (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    NativeModuli D K φ F n X x z → CountClass (G := G) (g := g) :=
  Quotient.lift (nativeClass D K φ F n X x z) (fun _ _ h ↦ h.2)

/-- Every isolated native orbit is counted, with no regularity-based selection. -/
abbrev NativeRigid (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  {u : NativeModuli D K φ F n X x z // IsOpen ({u} : Set (NativeModuli D K φ F n X x z))}

/-- The count presentation must cover all native rigid orbits and retain their actual class.
Construction of these equivalences is open, as are native regularity and compactness. -/
def NativeCounts (P : CountPresentation D) : Prop :=
  ClassInvariant D K φ F ∧ ∀ n X x z,
    ∃ e : P.rigid n X x z ≃ NativeRigid D K φ F (n + 1) X x z,
      ∀ u, P.relClass n X x z u = nativeModuliClass D K φ F (n + 1) X x z (e u).val

end JainFirst.Floer.V6
