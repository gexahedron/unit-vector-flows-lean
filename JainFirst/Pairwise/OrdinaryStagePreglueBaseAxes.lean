module

public import JainFirst.Pairwise.OrdinaryStagePreglueBase
public import JainFirst.Pairwise.TrineHeightFlowStructure
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.TrineHeightFlowStructure
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-!
# The original protected base Hamiltonian in full-dart height coordinates

The axes below merely write the existing vertex-product Hamiltonian in
the unchanged original dart indexing. The datum, its compatible structure,
and every original path remain unchanged.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped BigOperators ContDiff EuclideanSpace Manifold

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 TrineAmbient TrineReindex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The literal three local height axes, in the original vertex numbering. -/
def baseLocalAxes (ε : ℝ) (i : Fin 3) : Vec3 :=
  toLp 2 ![-(if i = 0 then ε else 0), 0, 0]

private theorem local_height_eq (ε : ℝ) (x : Fin 3 → UnitSphere) :
    firstSphereHeightHamiltonian ε (toTuple x) = sphereProductHeight (baseLocalAxes ε) x := by
  simp [firstSphereHeightHamiltonian, toTuple, sphereCoordinate,
    sphereProductHeight, baseLocalAxes, sphereHeightComponent,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

/-- The first local sphere carries the original local height; the other
two local spheres have zero axis. The indexing is the original full graph. -/
def baseAxes (ε : ℝ) (d : Dart E) : Vec3 :=
  baseLocalAxes ε ((Unconditional.PSS.vertexDartEquiv G φ).symm d).2

omit [Fintype V] [Fintype E] [DecidableEq E] in
@[simp] theorem baseAxes_apply (ε : ℝ) (j : V) (i : Fin 3) :
    baseAxes G φ ε (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩) = baseLocalAxes ε i := by
  simp only [baseAxes, Equiv.symm_apply_apply]

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- Exact equality of Hamiltonians, with no change to the selected base datum. -/
theorem base_height :
    (P.data ∅).hamiltonian = (mixedStageRoundData (baseAxes G φ ε)).hamiltonian := by
  ext q
  rw [base_hamiltonian_split G φ P, zero_add]
  simp_rw [piData_hamiltonian, F.height, local_height_eq]
  change (∑ j : V, sphereProductHeight (baseLocalAxes ε)
    (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j q.2)) = sphereProductHeight (baseAxes G φ ε) q.2
  simp only [sphereProductHeight, ← Equiv.sum_comp (Unconditional.PSS.vertexDartEquiv G φ), Fintype.sum_sigma,
    baseAxes_apply, blockRestrict]

private theorem local_height_field :
    chordVectorField (piData (F.data aL)) = fun _ ↦
      (sphereProductForm (Fin 3)).hamiltonianVectorField (sphereProductHeight (baseLocalAxes ε)) := by
  funext t x
  simp only [chordVectorField, piData_hamiltonian, F.height, local_height_eq]

/-- The same original base flow restricts to the exact original local flow. -/
theorem base_chordFlow_block (r t : ℝ) (x : Dart E → UnitSphere) (j : V) :
    blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j (chordFlow (P.data ∅) r t x) =
      chordFlow (piData (F.data aL)) r t (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j x) := by
  rw [chordFlow_eq_productRotation_of_height (P.data ∅) (baseAxes G φ ε)
      (mixedStageCompatibleCore_chordVectorField (baseAxes G φ ε) (base_height G φ P)),
    chordFlow_eq_productRotation_of_height (piData (F.data aL)) (baseLocalAxes ε)
      (local_height_field (F := F) (aL := aL))]
  funext i
  change TiltedTorus.sphereRotation
      (sphereHeightRotation (baseAxes G φ ε (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩)) (t - r))
        (x (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩)) =
    TiltedTorus.sphereRotation (sphereHeightRotation (baseLocalAxes ε i) (t - r))
      (x (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩))
  rw [baseAxes_apply]

/-- The original tuple presentation obeys the same literal flow identity. -/
theorem base_chordFlow_local (r t : ℝ) (x : Dart E → UnitSphere) (j : V) :
    toTuple (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j (chordFlow (P.data ∅) r t x)) =
      chordFlow (F.data aL) r t (toTuple (blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j x)) := by
  rw [base_chordFlow_block, toTuple_chordFlow]

end JainFirst.Pairwise.OrdinaryStagePreglue
