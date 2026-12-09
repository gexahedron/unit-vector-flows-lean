module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.GeometricCounts

/-!
# Seed independence of the selected chord data

The seed parameter `a` changes neither the chords nor the chord paths at the ends of the selected geometry `D⋆ a = selectedGeometry G φ a`. In public statements the generator
types of `D⋆ a` and `D⋆ a'` are not interchangeable (their equality needs the unexposed
definitions); this module gives the transport:

* `selectedGeometry_generators_seed`: `(D⋆ a).Generators X Y = (D⋆ a').Generators X Y`;
* `selectedGeneratorsSeedEquiv a a' X Y`: the transport equivalence, with
  `selectedGeneratorsSeedEquiv_val` (chord paths unchanged);
* `selectedGeometry_endPaths_seed`: the end chord paths of transported generators are the same.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

private theorem generators_seed_aux (a a' : Λ) (X Y : Label) :
    (selectedGeometry G φ a).Generators X Y = (selectedGeometry G φ a').Generators X Y :=
  rfl

/-- The generator types of the selected geometry do not depend on the seed parameter. -/
theorem selectedGeometry_generators_seed (a a' : Λ) (X Y : Label) :
    (selectedGeometry G φ a).Generators X Y = (selectedGeometry G φ a').Generators X Y :=
  generators_seed_aux G φ a a' X Y

/-- Transport of selected generators between seed parameters. -/
def selectedGeneratorsSeedEquiv (a a' : Λ) (X Y : Label) :
    (selectedGeometry G φ a).Generators X Y ≃ (selectedGeometry G φ a').Generators X Y :=
  Equiv.cast (selectedGeometry_generators_seed G φ a a' X Y)

private theorem val_aux (a a' : Λ) (X Y : Label) (g : (selectedGeometry G φ a).Generators X Y) :
    (selectedGeneratorsSeedEquiv G φ a a' X Y g).val = g.val :=
  rfl

/-- Transport keeps the chord path. -/
theorem selectedGeneratorsSeedEquiv_val (a a' : Λ) (X Y : Label)
    (g : (selectedGeometry G φ a).Generators X Y) :
    (selectedGeneratorsSeedEquiv G φ a a' X Y g).val = g.val :=
  val_aux G φ a a' X Y g

private theorem endPaths_aux (a a' : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))) :
    (selectedGeometry G φ a').endPaths X
        (fun i ↦ selectedGeneratorsSeedEquiv G φ a a' _ _ (x i))
        (selectedGeneratorsSeedEquiv G φ a a' _ _ z) =
      (selectedGeometry G φ a).endPaths X x z := by
  funext i
  cases i using Fin.cases with
  | zero => exact congrArg Subtype.val (rfl : selectedGeneratorsSeedEquiv G φ a a' _ _ z =
      selectedGeneratorsSeedEquiv G φ a a' _ _ z) |>.trans (val_aux G φ a a' _ _ z)
  | succ k => exact val_aux G φ a a' _ _ (x k)

/-- Transport keeps the end chord paths. -/
theorem selectedGeometry_endPaths_seed (a a' : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))) :
    (selectedGeometry G φ a').endPaths X
        (fun i ↦ selectedGeneratorsSeedEquiv G φ a a' _ _ (x i))
        (selectedGeneratorsSeedEquiv G φ a a' _ _ z) =
      (selectedGeometry G φ a).endPaths X x z :=
  endPaths_aux G φ a a' X x z

end JainFirst.Unconditional.Polygon.Centre
