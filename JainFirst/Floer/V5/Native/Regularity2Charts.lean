module

public import JainFirst.Floer.V5.Native.Regularity2Coverage
public import JainFirst.Floer.V5.Cards.MorseMinimum
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5_1.Regularity

/-!
# Countable extraction for a parameter-dependent native chart cover

The parameter and raw configuration are given the product topology. Imposing the
actual native equation is a subtype of that product, not a disjoint topological sum
over parameters. This is essential when parameters form an uncountable Banach space.

Second countability of this universal solution space is proved directly. If the
generator sets are countable, the disjoint union of all positive-arity problems is
also second countable. Every open cover of any designated universal locus therefore
has a countable subcover, without assuming the original atlas has countably many
charts. This does not construct the local weighted equations or their smoothness.
-/

public noncomputable section

open Function Set TopologicalSpace

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E]

/-- Raw configurations have the existing tree and compactified-trajectory topologies. -/
instance rawConfigurationTopology (n : ℕ) (X : Fin (n + 1) → Option V2.Label) :
    TopologicalSpace (V5_1.RawConfiguration (V := V) (E := E) n X) := by
  cases n with
  | zero => exact inferInstanceAs (TopologicalSpace (TreedMap (V := V) (E := E) X))
  | succ n => cases n with
    | zero => exact inferInstanceAs (TopologicalSpace
        (TreedMap (V := V) (E := E) X ⊕ PureMap (V := V) (E := E) (X 0) (X 1)))
    | succ n => exact inferInstanceAs (TopologicalSpace (TreedMap (V := V) (E := E) X))

/-- All raw configuration spaces are second countable in those fixed topologies. -/
instance rawConfigurationSecondCountable (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) :
    SecondCountableTopology (V5_1.RawConfiguration (V := V) (E := E) n X) := by
  cases n with
  | zero => exact treedMapSecondCountable X
  | succ n => cases n with
    | zero =>
      exact inferInstanceAs (SecondCountableTopology
        (TreedMap (V := V) (E := E) X ⊕ PureMap (V := V) (E := E) (X 0) (X 1)))
    | succ n => exact treedMapSecondCountable X

variable {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- The existing generator equivalences transfer Morse finiteness and countability of
the actual distinct-support intersections to the hybrid generator sets. -/
theorem countable_generators_of_morse_and_intersections
    (hm : MorseAdmissible D.morse)
    (hinter : ∀ A B : V2.Label, A ≠ B →
      (placedLabels G g A ∩ placedLabels G g B).Countable)
    (X Y : Option V2.Label) : Countable (D.Generators X Y) := by
  by_cases h : V2.decoration X = V2.decoration Y
  · have : Countable (Critical D.morse (V2.decoration X)) :=
      (hm.finite_critical _).countable.to_subtype
    exact (selfGeneratorsEquiv G g D.morse X Y h).injective.countable
  · have : Countable ↥(decoratedLabels G g X ∩ decoratedLabels G g Y) :=
      (hinter _ _ h).to_subtype
    exact (transverseGeneratorsEquiv G g D.morse X Y h).injective.countable

/-- The tilted-torus premises leave only the vertex/edge intersection for generator
countability. In the disjointness branch this last input holds for the empty set. -/
theorem countable_generators_of_tilt_and_vertexEdge
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hm : MorseAdmissible D.morse)
    (htilt : TiltedTorusPremises G φ g)
    (hVE : (G.vertexConstraint ∩ Graph.edgeConstraint E).Countable)
    (X Y : Option V2.Label) : Countable (D.Generators X Y) := by
  have hTV : (placedLabels G g .torus ∩ G.vertexConstraint).Countable := by
    have := htilt.2.2.2.1
    exact Set.to_countable _
  have hTE : (placedLabels G g .torus ∩ Graph.edgeConstraint E).Countable := by
    have := htilt.2.2.2.2.1
    exact Set.to_countable _
  apply countable_generators_of_morse_and_intersections D hm _ X Y
  intro A B hAB
  cases A <;> cases B
  · exact (hAB rfl).elim
  · exact hVE
  · simpa only [placedLabels, inter_comm] using hTV
  · simpa only [placedLabels, inter_comm] using hVE
  · exact (hAB rfl).elim
  · simpa only [placedLabels, inter_comm] using hTE
  · exact hTV
  · exact hTE
  · exact (hAB rfl).elim

variable
  {P : Type*} [TopologicalSpace P]
  (K : P → V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Universal solutions are the actual native solutions in parameter/raw coordinates.
This definition carries no regularity, coverage or smoothness assertion. -/
abbrev UniversalNativeConfiguration (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  {v : P × V5_1.RawConfiguration (V := V) (E := E) n X //
    ∃ u : V5_1.NativeConfiguration D (K v.1) φ F n X x z,
      V5_1.rawConfiguration D (K v.1) φ F n X x z u = v.2}

/-- The actual universal solution space is second countable for second-countable
parameters. No continuity of the equation is needed to pass to this subtype. -/
instance universalNativeSecondCountable [SecondCountableTopology P]
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    SecondCountableTopology (UniversalNativeConfiguration D K φ F n X x z) :=
  Subtype.secondCountableTopology
    {v : P × V5_1.RawConfiguration (V := V) (E := E) n X |
      ∃ u : V5_1.NativeConfiguration D (K v.1) φ F n X x z,
        V5_1.rawConfiguration D (K v.1) φ F n X x z u = v.2}

/-- The indices of all positive-arity native problems, retaining every generator. -/
abbrev NativeProblemIndex :=
  Σ n : ℕ, Σ X : Fin (n + 2) → Option V2.Label,
    (∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ)) ×
      D.Generators (X 0) (X (Fin.last (n + 1)))

/-- Countability of the actual generator sets suffices for countably many problems.
Finiteness of those sets, when proved geometrically, is more than enough. -/
instance nativeProblemIndexCountable
    [∀ X Y, Countable (D.Generators X Y)] : Countable (NativeProblemIndex D) := by
  infer_instance

/-- The universal solution space of every positive-arity problem simultaneously. -/
abbrev AllUniversalNativeConfigurations :=
  Σ i : NativeProblemIndex D,
    UniversalNativeConfiguration D K φ F (i.1 + 1) i.2.1 i.2.2.1 i.2.2.2

/-- All arities and all generator profiles together still have a countable basis. -/
instance allUniversalNativeSecondCountable [SecondCountableTopology P]
    [∀ X Y, Countable (D.Generators X Y)] :
    SecondCountableTopology (AllUniversalNativeConfigurations D K φ F) := by
  infer_instance

/-- Any open universal chart cover has a countable subcover on its designated locus.
The locus may include all good representatives and all isolated native orbits. -/
theorem countable_all_universal_native_cover [SecondCountableTopology P]
    [∀ X Y, Countable (D.Generators X Y)] {ι : Type*}
    (Q : Set (AllUniversalNativeConfigurations D K φ F))
    (U : ι → Set (AllUniversalNativeConfigurations D K φ F))
    (hopen : ∀ i, IsOpen (U i)) (hcover : Q ⊆ ⋃ i, U i) :
    ∃ c : Set ι, c.Countable ∧ Q ⊆ ⋃ i ∈ c, U i :=
  (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover U hopen hcover

end JainFirst.Floer.V5.Native
