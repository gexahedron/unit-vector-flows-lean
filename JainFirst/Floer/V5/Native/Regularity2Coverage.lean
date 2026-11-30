module

public import JainFirst.Floer.V5_1.Regularity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.Lindelof
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5_1.Native

/-!
# Countable covers of the actual native configuration spaces

The topology here is the one fixed by V5.1 before regularity or isolated points are
selected. Finite tree shapes are countable, and the component maps and compactified
paths have second-countable compact-open topologies. The induced native topology is
therefore second countable, even though unused trajectory extensions are forgotten.

Consequently any open local cover, including a cover of the interior representatives,
has a countable subcover. This constructs the countable extraction; existence and
smoothness of the weighted local equations are separate analytic obligations.
-/

public noncomputable section

open Function Set TopologicalSpace

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

private abbrev ShapeCode (n : ℕ) :=
  Σ m : ℕ, Σ a : Fin (m + 1) → ℕ,
    (∀ v, Fin (a v + 1) → Fin (n + 1)) ×
      (Fin (m + 1) → Option (Σ v, Fin (a v))) ×
      (Fin n → Σ v, Fin (a v)) × (Fin (m + 1) → List ℕ)

private def encodeShape {n : ℕ} (S : TreedShape n) : ShapeCode n :=
  ⟨S.extraVertices, S.arity, S.position, S.parent, S.leaf, S.address⟩

private def decodeShape {n : ℕ} (c : ShapeCode n) : TreedShape n :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩

/-- The actual finite ordered domain trees form a countable type. -/
instance treedShapeCountable (n : ℕ) : Countable (TreedShape n) :=
  Function.Injective.countable (f := encodeShape) fun a b h ↦ by
    have h' := congrArg decodeShape h
    exact h'

/-- Domain types have the discrete topology specified in `TreedDisks`. -/
instance treedShapeDiscreteTopology (n : ℕ) : DiscreteTopology (TreedShape n) := ⟨rfl⟩

variable {V E : Type} [Fintype V] [Fintype E]

/-- The fixed topology on all off-shell trees is second countable. -/
instance treedMapSecondCountable {n : ℕ} (X : Fin (n + 1) → Option V2.Label) :
    SecondCountableTopology (TreedMap (V := V) (E := E) X) :=
  secondCountableTopology_induced _ _ _

/-- The fixed topology on all pure trajectories is second countable. -/
instance pureMapSecondCountable (X Y : Option V2.Label) :
    SecondCountableTopology (PureMap (V := V) (E := E) X Y) :=
  secondCountableTopology_induced _ _ _

end JainFirst.Floer.V5

namespace JainFirst.Floer.V5.Native

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Every actual V5.1 configuration space is second countable, in every arity. -/
instance nativeConfigurationSecondCountable (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    SecondCountableTopology (V5_1.NativeConfiguration D K φ F n X x z) := by
  cases n with
  | zero => dsimp only [V5_1.nativeTopology, V5_1.NativeConfiguration,
              V5_1.TreeConfiguration]
            exact Subtype.secondCountableTopology
              {u : TreedMap (V := V) (E := E) X | V5_1.IsTreedSolution D K φ F X x z u}
  | succ n => cases n with
    | zero => dsimp only [V5_1.nativeTopology, V5_1.NativeConfiguration,
                V5_1.TreeConfiguration]
              have : SecondCountableTopology
                  {u : TreedMap (V := V) (E := E) X |
                    V5_1.IsTreedSolution D K φ F X x z u} :=
                Subtype.secondCountableTopology _
              have : SecondCountableTopology
                  {u : PureMap (V := V) (E := E) (X 0) (X 1) |
                    IsPureSolution D φ F (X 0) (X 1) (x 0) z u} :=
                Subtype.secondCountableTopology _
              exact inferInstanceAs (SecondCountableTopology
                ({u : TreedMap (V := V) (E := E) X |
                    V5_1.IsTreedSolution D K φ F X x z u} ⊕
                  {u : PureMap (V := V) (E := E) (X 0) (X 1) |
                    IsPureSolution D φ F (X 0) (X 1) (x 0) z u}))
    | succ n => dsimp only [V5_1.nativeTopology, V5_1.NativeConfiguration,
                  V5_1.TreeConfiguration]
                exact Subtype.secondCountableTopology
                  {u : TreedMap (V := V) (E := E) X | V5_1.IsTreedSolution D K φ F X x z u}

/-- Every open cover of any designated set of native solutions has a countable subcover.
The set can include all isolated orbits' representatives, without a regularity filter. -/
theorem countable_native_open_cover {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {ι : Type*}
    (Q : Set (V5_1.NativeConfiguration D K φ F n X x z))
    (U : ι → Set (V5_1.NativeConfiguration D K φ F n X x z))
    (hopen : ∀ i, IsOpen (U i)) (hcover : Q ⊆ ⋃ i, U i) :
    ∃ c : Set ι, c.Countable ∧ Q ⊆ ⋃ i ∈ c, U i :=
  (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover U hopen hcover

/-- Neighborhoods in the native topology have a countable extraction on any locus.
In particular the locus may be precisely all `GoodRepresentative`s. -/
theorem countable_native_neighborhood_cover {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (Q : Set (V5_1.NativeConfiguration D K φ F n X x z))
    (U : V5_1.NativeConfiguration D K φ F n X x z →
      Set (V5_1.NativeConfiguration D K φ F n X x z))
    (hU : ∀ u ∈ Q, U u ∈ nhdsWithin u Q) :
    ∃ c ⊆ Q, c.Countable ∧ Q ⊆ ⋃ u ∈ c, U u :=
  countable_cover_nhdsWithin hU

end JainFirst.Floer.V5.Native
