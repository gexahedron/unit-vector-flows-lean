module

public import JainFirst.Unconditional.Torus.SelectedTorusChords
public import JainFirst.Unconditional.Polygon.Spec.GateFacts
import all JainFirst.Unconditional.Torus.SelectedTorusChords
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# S1: the corner equivalence for the torus pairs of the selected geometry

For a height Hamiltonian on `ι → S²` with finitely many Clifford-torus chords, a chord is
determined by its initial point, which lies in `∏_d (E ∩ R_d⁻¹ E)` (`E` the equator, `R_d` the
time-one rotation of factor `d`); each factor intersection is exactly the two antipodal corners
`pairCorner (R_d) _ false/true`. Hence (`cliffordCornerEquiv`)

`HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι) ≃ (ι → Bool)`,

with the initial point of the chord of `s` equal to `pairCorner (R_d) _ (s d)` in factor `d`
(`cliffordCornerEquiv_symm_start`). For the selected geometry `selectedGeometry G φ a` the four
torus pairs carry the height pair (`selectedGeometry_generators_torus`), so each of their chord
types is `Dart E → Bool` (`selectedTorusCornerEquiv`). In particular this holds for the mixed
pair `(none, some .torus)` and the source pair `(some .torus, some .torus)` of the M4 route.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

section Clifford

variable {ι : Type} [Fintype ι] (B : StripData (sphereProductForm ι)) (a : ι → Vec3)

/-- The time-one rotation of factor `d`. -/
def heightRotation (d : ι) : SO₃ := sphereHeightRotation (a d) (1 - 0)

variable (hB : chordVectorField B = fun _ ↦
    (sphereProductForm ι).hamiltonianVectorField (sphereProductHeight a))
include hB

/-- With finitely many chords, every factor equator pair is finite. -/
theorem equatorPair_finite_of_chords
    [hfin : Finite (HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι))] (d : ι) :
    (equatorPair (heightRotation a d)).Finite := by
  let hform := (sphereProductForm_isSymplectic ι).isNondegenerate
  let e := chordInitialEquiv B hform (L₀ := cliffordTorus ι) (L₁ := cliffordTorus ι)
  have hset := chordInitialPoints_cliffordTorus_of_height B a hB
  have hP : Finite (∀ d, (sphereEquator ∩ sphereRotation (sphereHeightRotation (a d) (1 - 0)) ⁻¹'
      sphereEquator : Set UnitSphere)) := by
    have : Finite (chordInitialPoints B (cliffordTorus ι) (cliffordTorus ι)) :=
      Finite.of_equiv _ e
    rw [hset] at this
    exact Finite.of_equiv _ (productIntersectionEquiv _ _)
  have hne : ∀ d, Nonempty (sphereEquator ∩
      sphereRotation (sphereHeightRotation (a d) (1 - 0)) ⁻¹' sphereEquator : Set UnitSphere) :=
    fun d ↦ (equatorPair_nonempty (sphereHeightRotation (a d) (1 - 0))).to_subtype
  exact Set.finite_coe_iff.mp (@Finite.of_surjective _ _ hP (Function.eval d)
    (@Function.surjective_eval _ _ hne d))

/-- The factor coefficient condition (the rotated equator is not the equator). -/
theorem heightRotation_coeffs_ne_zero
    [Finite (HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι))] (d : ι) :
    ((heightRotation a d : Matrix (Fin 3) (Fin 3) ℝ) 2 0) ^ 2 +
      ((heightRotation a d : Matrix (Fin 3) (Fin 3) ℝ) 2 1) ^ 2 ≠ 0 :=
  equatorPair_coeffs_ne_zero _ (equatorPair_finite_of_chords B a hB d)

/-- **Corner equivalence (S1).** Chords of a height Hamiltonian between Clifford tori with
finitely many chords are the corner patterns `ι → Bool`. -/
def cliffordCornerEquiv [Finite (HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι))] :
    HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι) ≃ (ι → Bool) :=
  (chordInitialEquiv B (sphereProductForm_isSymplectic ι).isNondegenerate).trans
    ((Equiv.subtypeEquivProp (congrArg (fun s : Set (ι → UnitSphere) ↦ (· ∈ s)) (chordInitialPoints_cliffordTorus_of_height B a hB))).trans
      ((productIntersectionEquiv _ _).trans
        (Equiv.piCongrRight fun d ↦
          (pairCornerEquiv (heightRotation a d)
            (heightRotation_coeffs_ne_zero B a hB d)).symm)))

/-- The initial point of the chord with corner pattern `s` is `pairCorner` in every factor. -/
theorem cliffordCornerEquiv_symm_start
    [Finite (HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι))] (s : ι → Bool) (d : ι) :
    ((cliffordCornerEquiv B a hB).symm s).val chordStart d =
      pairCorner (heightRotation a d) (heightRotation_coeffs_ne_zero B a hB d) (s d) := by
  set e := chordInitialEquiv B (sphereProductForm_isSymplectic ι).isNondegenerate
    (L₀ := cliffordTorus ι) (L₁ := cliffordTorus ι)
  set p := ((Equiv.subtypeEquivProp (congrArg (fun s : Set (ι → UnitSphere) ↦ (· ∈ s)) (chordInitialPoints_cliffordTorus_of_height B a hB))).trans
      ((productIntersectionEquiv _ _).trans
        (Equiv.piCongrRight fun d ↦
          (pairCornerEquiv (heightRotation a d)
            (heightRotation_coeffs_ne_zero B a hB d)).symm))).symm s
  have h1 : (cliffordCornerEquiv B a hB).symm s = e.symm p := rfl
  have h2 : (e (e.symm p)).val = (e.symm p).val chordStart := rfl
  rw [h1, ← h2, Equiv.apply_symm_apply]
  rfl

end Clifford

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

local notation "pair₀" => roundGraphHeightPairData G φ
local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-- The finitely many chords of the selected universal torus self pair. -/
theorem finite_heightTorusChords :
    Finite (HamiltonianChord (pair₀ none none) (V2.decoratedLabels G none)
      (V2.decoratedLabels G none)) :=
  @Finite.of_fintype _ (roundGraphHeightPairGenerators G φ none none)

/-- **S1 for the height pair.** -/
def heightTorusCornerEquiv :
    HamiltonianChord (pair₀ none none) (V2.decoratedLabels G none) (V2.decoratedLabels G none) ≃
      (Dart E → Bool) :=
  @cliffordCornerEquiv _ _ _ (roundGraphHeightAxes G φ none none)
    (roundGraphHeightPairData_vectorField G φ none none) (finite_heightTorusChords G φ)

/-- The four torus chord types of the selected geometry are the chords of the height pair. -/
theorem selectedGeometry_generators_torus (a : Λ) {X Y : Option V2.Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus) :
    (Polygon.selectedGeometry G φ a).Generators X Y =
      HamiltonianChord (pair₀ none none) (V2.decoratedLabels G none)
        (V2.decoratedLabels G none) := by
  have hdn : V2.decoration (none : Option V2.Label) = .torus := rfl
  have hLX : V2.decoratedLabels G X = V2.decoratedLabels G none := by
    change V2.graphLabels G (V2.decoration X) = V2.graphLabels G (V2.decoration none)
    rw [hX, hdn]
  have hLY : V2.decoratedLabels G Y = V2.decoratedLabels G none := by
    change V2.graphLabels G (V2.decoration Y) = V2.graphLabels G (V2.decoration none)
    rw [hY, hdn]
  change HamiltonianChord ((Polygon.selectedGeometry G φ a).pairData X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) = _
  rw [Polygon.selectedGeometry_pairData_torus G φ a hX hY,
    Polygon.roundGraphHeightPairData_eq_of_decoration G φ (X' := none) (Y' := none)
      (hX.trans hdn.symm) (hY.trans hdn.symm), hLX, hLY]

/-- **S1 for the selected geometry.** Each torus chord type of `selectedGeometry G φ a` is the
set of corner patterns `Dart E → Bool`. -/
def selectedTorusCornerEquiv (a : Λ) {X Y : Option V2.Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus) :
    (Polygon.selectedGeometry G φ a).Generators X Y ≃ (Dart E → Bool) :=
  (Equiv.cast (selectedGeometry_generators_torus G φ a hX hY)).trans (heightTorusCornerEquiv G φ)

/-- The torus chord types have `2 ^ card (Dart E)` elements. -/
theorem card_selectedTorusGenerators (a : Λ) {X Y : Option V2.Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus) :
    Nat.card ((Polygon.selectedGeometry G φ a).Generators X Y) = 2 ^ Fintype.card (Dart E) := by
  classical
  rw [Nat.card_congr (selectedTorusCornerEquiv G φ a hX hY), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]

end Selected

end JainFirst.Unconditional.Torus
