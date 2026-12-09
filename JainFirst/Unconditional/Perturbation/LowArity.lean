module

public import JainFirst.Unconditional.Perturbation.Prescription
public import JainFirst.Unconditional.Polygon.Spec.PairRegularity
public import JainFirst.Unconditional.Polygon.Torus.TorusRegularity
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# Arities zero and one: their own inputs (node `hamiltonian-relative-extension`, HRE-4)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9h–9j: perturbation data are
chosen for `d ≥ 2`; arity one carries the Floer data of the pairs (chosen first and generic among
Floer data, §9j), and no domain-moduli faces occur in arities zero and one (the strip and the
once-punctured disc have no moduli, and every vertex of a stable domain tree is stable).

The selected seed acts only in the stable arities. Its family is therefore constant in arities
zero and one, and those arities need their own inputs:

* `selectedGeometry_polygonData_lt_two`: for every seed parameter, the arity-`0` and arity-`1`
  data are those of the block geometry (`blockSeedFamilyFloerGeometry_small`);
* `selectedGeometry_complexStructure`: the almost complex structures do not vary in the family
  (the relative extension is purely Hamiltonian);
* `selectedGeometry_unary`: the unary data are the strip data of the selected pairs; their own
  family is the regular relative pair family: `selectedPair_regularityAcceptance_unconditional`
  (all sixteen pairs, the torus input discharged by `Polygon.Torus.torusStripRegularity`);
* `selectedGeometry_nullary`: the nullary datum is the fixed harmonic-prepared datum for every
  parameter; no seed direction acts there. Its own family is the input of node `nullary-data`
  and is not supplied here.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)

/-- **HRE-4(a), frozen arities.** For every seed parameter, the arity-`0` and arity-`1` data of the
selected geometry are those of the block geometry: no seed direction acts there. -/
theorem selectedGeometry_polygonData_lt_two (a : Λ) {m : ℕ} (hm : m < 2) (X : Fin (m + 1) → Label)
    (d : PolygonDomain m) :
    (Polygon.selectedGeometry G φ a).polygonData m X d =
      (Polygon.selectedBlockGeometry G φ).polygonData m X d := by
  unfold Polygon.selectedGeometry blockSeedParameterGeometry
  exact blockSeedFamilyFloerGeometry_small _ _ _ hm X d

/-- The selected family is constant in arities zero and one. -/
theorem selectedGeometry_polygonData_lt_two_eq (a a' : Λ) {m : ℕ} (hm : m < 2)
    (X : Fin (m + 1) → Label) (d : PolygonDomain m) :
    (Polygon.selectedGeometry G φ a).polygonData m X d =
      (Polygon.selectedGeometry G φ a').polygonData m X d := by
  rw [selectedGeometry_polygonData_lt_two G φ a hm, selectedGeometry_polygonData_lt_two G φ a' hm]

/-- The almost complex structures of the selected family do not depend on the seed parameter: the
relative extension is Hamiltonian only. -/
theorem selectedGeometry_complexStructure (a : Λ) {n : ℕ} (X : Fin (n + 1) → Label)
    (d : PolygonDomain n) :
    ((Polygon.selectedGeometry G φ a).polygonData n X d).complexStructure =
      ((Polygon.selectedBlockGeometry G φ).polygonData n X d).complexStructure := by
  unfold Polygon.selectedGeometry blockSeedParameterGeometry
  exact blockSeedFamilyFloerGeometry_structure _ _ _ X d

/-- **HRE-4(b), arity one.** The unary data of every member are the strip data of the selected
pair. -/
theorem selectedGeometry_unary (a : Λ) (X : Fin 2 → Label) (d : PolygonDomain 1) :
    (Polygon.selectedGeometry G φ a).polygonData 1 X d =
      UnaryStrip.polygonData (Polygon.selectedPair G φ (X 0) (X 1)) d := by
  rw [selectedGeometry_polygonData_lt_two G φ a (by norm_num)]
  exact blockFloerGeometry_unary _ _ _ _ X d

/-- **HRE-4(b), the own input of arity one.** The selected pair family is regular: native pair
regularity for all sixteen ordered pairs at the selected weight, with no remaining premise. -/
theorem selectedPair_regularityAcceptance_unconditional (X Y : Label) :
    ∃ gap : HamiltonianChord (Polygon.selectedPair G φ X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance (Polygon.selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y)
        4 (Polygon.selectedWeight G φ) (chordFlow (Polygon.selectedPair G φ X Y) 0) gap :=
  Polygon.selectedPair_regularityAcceptance G φ (Polygon.Torus.torusStripRegularity G φ) X Y

/-- **HRE-4(c), arity zero.** The nullary datum of every member is the fixed harmonic-prepared
datum of the selected pairs; the seed supplies no nullary direction. The nullary family needed for
nullary regularity is the input of node `nullary-data`, not supplied by the seed. -/
theorem selectedGeometry_nullary (a : Λ) (X : Fin 1 → Label) (d : PolygonDomain 0) :
    (Polygon.selectedGeometry G φ a).polygonData 0 X d =
      (harmonicPreparedFloerGeometry (Polygon.selectedPair G φ) (V4.potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E))
        (Polygon.selectedDegree G φ)).polygonData 0 X d := by
  rw [selectedGeometry_polygonData_lt_two G φ a (by norm_num)]
  exact blockFloerGeometry_zero _ _ _ _ X d

end JainFirst.Unconditional.Perturbation
