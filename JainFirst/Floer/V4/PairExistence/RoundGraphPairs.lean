module

public import JainFirst.Floer.V4.PairExistence.PairExistence
public import JainFirst.Floer.V4.PairExistence.RoundReference
public import JainFirst.NativeInterface.Data
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.GeometricCounts
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# Selected graph pairs with the fixed round complex structure

One choice of actual strip data supplies all finite chord bases, the native
boundary values at both ends, and the zero-Hamiltonian prescription for disjoint
supports.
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
local notation "GraphPoint" => Dart E → UnitSphere
local notation "Jround" => potentialProductStructure (Dart E)

private theorem exists_roundGraphPairData :
    ∃ pairs : Option V2.Label → Option V2.Label → StripData DartForm,
      ∃ _fG : ∀ X Y, Fintype
          (HamiltonianChord (pairs X Y) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)),
        (∀ X Y, (pairs X Y).complexStructure = (roundReferenceStripData (Dart E)).complexStructure) ∧
        (∀ X Y, NondegenerateChordEndpoints
          (I₀ := V5.braneModel V E (V2.decoration X))
          (I₁ := V5.braneModel V E (V2.decoration Y)) (pairs X Y)
          (decoratedBraneParam G φ (V2.decoration X))
          (decoratedBraneParam G φ (V2.decoration Y))) ∧
        ∀ X Y, (∀ t x, (pairs X Y).hamiltonian (t, x) = 0) ↔
          ¬ (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty :=
  exists_selected_decoratedBrane_pairData G φ (fun _ _ ↦ roundReferenceStripData (Dart E))
    (fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩)

/-- The selected literal strip data for every decorated ordered pair. -/
def roundGraphPairData : Option V2.Label → Option V2.Label → StripData DartForm :=
  (exists_roundGraphPairData G φ).choose

/-- The finite actual chord bases of that same chosen family. -/
@[instance_reducible] def roundGraphPairGenerators (X Y : Option V2.Label) :
    Fintype (HamiltonianChord (roundGraphPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :=
  (exists_roundGraphPairData G φ).choose_spec.choose X Y

/-- Every member has identically the fixed round product structure at every strip time. -/
theorem roundGraphPairData_complexStructure (X Y : Option V2.Label) (t : ℝ) (x : GraphPoint) :
    (roundGraphPairData G φ X Y).complexStructure.tangentEndomorphism (t, x) =
      (Jround).toEndomorphism x := by
  have h := (exists_roundGraphPairData G φ).choose_spec.choose_spec.1 X Y
  change (roundGraphPairData G φ X Y).complexStructure = _ at h
  rw [h]
  rfl

/-- The endpoint nondegeneracy theorem for the distinguished choice. -/
theorem roundGraphPairData_nondegenerate (X Y : Option V2.Label) :
    NondegenerateChordEndpoints
      (I₀ := V5.braneModel V E (V2.decoration X))
      (I₁ := V5.braneModel V E (V2.decoration Y)) (roundGraphPairData G φ X Y)
      (decoratedBraneParam G φ (V2.decoration X))
      (decoratedBraneParam G φ (V2.decoration Y)) :=
  (exists_roundGraphPairData G φ).choose_spec.choose_spec.2.1 X Y

/-- The distinguished family uses identically zero H exactly on disjoint supports. -/
theorem roundGraphPairData_zero_iff (X Y : Option V2.Label) :
    (∀ t x, (roundGraphPairData G φ X Y).hamiltonian (t, x) = 0) ↔
      ¬ (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty :=
  (exists_roundGraphPairData G φ).choose_spec.choose_spec.2.2 X Y

/-- There are no actual chords for the selected disjoint pairs. -/
theorem roundGraphPairData_isEmpty (X Y : Option V2.Label)
    (h : ¬ (V2.decoratedLabels G X ∩ V2.decoratedLabels G Y).Nonempty) :
    IsEmpty (HamiltonianChord (roundGraphPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :=
  isEmpty_chords_of_zero_of_disjoint _ ((roundGraphPairData_zero_iff G φ X Y).2 h) h

end JainFirst.Floer.V4
