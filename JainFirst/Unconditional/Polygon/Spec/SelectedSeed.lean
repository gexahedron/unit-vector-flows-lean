module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# The selected seed coefficients: density and own-arity reading (for the genericity argument)

The seed coefficients `selectedSeedCoefficient E` of `D⋆` are the coefficients `κ` chosen from
`V5.Native.exists_polygonHamiltonianSeedParameters` on `Dart E → UnitSphere`. For the later
genericity argument (Banach Sard–Smale over the separable `ℓ¹` parameter space
`V5.Native.HamiltonianSeedParameters`) the remaining properties of the SAME choice are exported:

* `selectedSeedField E j` and `selectedSeedWeight E k` (`selectedSeedWeight_pos`): the seed fields and
  their positive weights;
* `selectedSeedField_dense`: the seed fields are `C¹`-dense among smooth seed fields;
* `selectedSeedCoefficient_single`: the coordinate `Nat.pair s j` of the parameter acts only in arity
  `s`, as `w (Nat.pair s j) • f j` (own-arity perturbation; other arities untouched).

Note: the seed acts only in stable arities (`n ≥ 2`); arities `0` and `1` and the pair data are frozen
(`blockSeedFamilyFloerGeometry_small`, `selectedGeometry_pairData`), so unary regularity comes from
the pair data (Spec/PairRegularity.lean), never from the seed.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (E : Type) [Fintype E]

/-- The seed fields of the selected seed coefficients. -/
def selectedSeedField :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose

/-- The positive weights of the selected seed coefficients. -/
def selectedSeedWeight : ℕ → ℝ :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose_spec.choose

theorem selectedSeedWeight_pos (k : ℕ) : 0 < selectedSeedWeight E k :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose_spec.choose_spec.choose_spec.1 k

/-- **Density**: the selected seed fields are `C¹`-dense among the smooth seed fields. -/
theorem selectedSeedField_dense :
    ∀ g, V5.Native.hamiltonianSeedToC1 g ∈
      closure (range (V5.Native.hamiltonianSeedToC1 ∘ selectedSeedField E)) :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose_spec.choose_spec.choose_spec.2.2.2.1

/-- **Own-arity reading**: the parameter coordinate `Nat.pair s j` perturbs only arity `s`, by the
weighted seed field `j`. -/
theorem selectedSeedCoefficient_single (r s j : ℕ) (ζ : ℂ) (x : Dart E → UnitSphere) :
    selectedSeedCoefficient E r ζ x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
      if s = r then selectedSeedWeight E (Nat.pair s j) • selectedSeedField E j ((ζ : OnePoint ℂ), x)
      else 0 :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose_spec.choose_spec.choose_spec.2.2.2.2 r s j ζ x

end JainFirst.Unconditional.Polygon
