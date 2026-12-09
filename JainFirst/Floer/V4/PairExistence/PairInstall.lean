module

public import JainFirst.Floer.V4.PairExistence.RoundGraphPairs
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.GeometricCounts

/-!
# Installing the chosen graph pairs in a common geometry

Pointwise equality of the actual pair data transfers the selected finite bases,
the vertex/edge disjoint rule, and the native boundary values.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
local notation "DartForm" => sphereProductForm (Dart E)
local notation "Jround" => potentialProductStructure (Dart E)

/-- Equal actual pair data transfer the existing finite bases to the common geometry. -/
@[instance_reducible] def roundGraphGeometryGenerators
    (A : FloerGeometry (form := DartForm) (V2.decoratedLabels G))
    (hA : ∀ X Y : Option V2.Label, A.pairData X Y = roundGraphPairData G φ X Y)
    (X Y : Option V2.Label) : Fintype (A.Generators X Y) := by
  change Fintype (HamiltonianChord (A.pairData X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y))
  rw [hA X Y]
  exact roundGraphPairGenerators G φ X Y

/-- Installing the selected pairs in a geometry discharges its frozen vertex/edge
disjointness card. -/
theorem disjointPairHamiltonian_of_roundGraphPairData
    (A : FloerGeometry (form := DartForm) (V2.decoratedLabels G))
    (hA : ∀ X Y : Option V2.Label, FloerGeometry.pairData A X Y = roundGraphPairData G φ X Y) :
    DisjointPairHamiltonian G A := by
  unfold DisjointPairHamiltonian
  rw [hA (some .vertex) (some .edge)]
  exact (roundGraphPairData_zero_iff G φ (some .vertex) (some .edge)).2

/-- For a geometry with the selected pairs, the actual native boundary-structure
predicate is equivalent to its polygon side equations. -/
theorem boundaryStructures_iff_of_roundGraphPairData
    (A : FloerGeometry (form := DartForm) (V2.decoratedLabels G))
    (hA : ∀ X Y : Option V2.Label, FloerGeometry.pairData A X Y = roundGraphPairData G φ X Y) :
    NativeInterface.BoundaryStructures A (fun _ ↦ Jround) ↔
      ∀ n (X : Fin (n + 1) → Option V2.Label) d i z, z ∈ d.side i →
        (A.polygonData n X d).complexStructure z = Jround := by
  constructor
  · intro h
    exact fun n X d i z hz ↦ h.2.2 n X d i z hz
  · intro h
    refine ⟨?_, ?_, fun n X d i z hz ↦ h n X d i z hz⟩
    · intro X Y x
      rw [hA X Y]
      exact roundGraphPairData_complexStructure G φ X Y 0 x
    · intro X Y x
      rw [hA X Y]
      exact roundGraphPairData_complexStructure G φ X Y 1 x

end JainFirst.Floer.V4
