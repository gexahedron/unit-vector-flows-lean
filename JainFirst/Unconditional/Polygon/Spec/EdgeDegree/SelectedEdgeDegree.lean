module

public import JainFirst.Unconditional.Polygon.Spec.EdgeDegree.EdgeChordPairing
public import JainFirst.Unconditional.Polygon.Spec.Summary
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordSign
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.V4.PairExistence.GraphBraneProductOrientation
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-!
# Both antidiagonal chords of the selected height model are even

Node `antidiagonal-morse` (manuscript `paper/v2_simplified_main/torus_generation_route.tex`,
revision 6, §4.3, Lemma `lem:edge`: *a height function on `A ≅ S²` and a small Hamiltonian image
... The local graph-of-a-Hessian index computation gives their Morse parities, both even*), on the
selected height model `roundGraphHeightPairData G φ (some .edge) (some .edge)` used by every edge
self pair of the selected geometry `D⋆ a`.

The time-one map of the selected height Hamiltonian is the product of the rotations
`R_d = exp(A_d)` (`chordFlow_eq_productRotation_of_height`). On an edge `e` the chord start is
`(y, -y)` with `y` one of the two fixed points of the relative rotation `Q_e = R_{(e,1)}⁻¹ R_{(e,0)}`
(the two critical points of the height function along its axis, of indices `0` and `2`). The
ordered pairing of the brane with its transported copy is the Gram matrix of
`β_e(x, z) = y ⬝ (x × (z - Q_e z))` up to a positive change of positive bases
(`edgeChordPairing_det_nonneg`): the geometric degree is `0` for both chords of every edge, hence
for every edge self chord of `D⋆ a`.

* `roundGraphHeight_edgeSelf_intersectionDeterminant_pos`, `roundGraphHeight_edgeSelf_geometricDegree`.
* `selectedGeometry_edgeSelfDegree`: the spec field `edgeSelfDegree` for every seed parameter.
* `selectedGeometrySpec_of_countParities`: the specification of `D⋆ a` from its three count
  parity fields alone (intermediate: those fields remain open).
-/

public noncomputable section

open Function Manifold Matrix Module Set
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Polygon.EdgeDegree

open TauCeti JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The height rotations at opposite times are inverse. -/
theorem sphereHeightRotation_neg_mul (a : Vec3) (t : ℝ) :
    sphereHeightRotation a (-t) * sphereHeightRotation a t = 1 := by
  apply Subtype.ext
  simp only [sphereHeightRotation, Submonoid.coe_mul, OneMemClass.coe_one]
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul,
    neg_add_cancel, zero_smul, NormedSpace.exp_zero]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The tail rotation preserves the product orientation of the antidiagonal brane. -/
private theorem graphBraneChordOrientation_edge_tailRotation (R : Dart E → SO₃) (z : E → UnitSphere) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt (I := sphereProductModel E)
      (I' := sphereProductModel E) (M := E → UnitSphere) (M' := E → UnitSphere)
      (graphBraneChordOrientation G φ .edge : TauCeti.Manifold.Orientation (sphereProductModel E)
        (E → UnitSphere) (Fin (Fintype.card (Dart E))))
      (graphBraneChordOrientation G φ .edge : TauCeti.Manifold.Orientation (sphereProductModel E)
        (E → UnitSphere) (Fin (Fintype.card (Dart E))))
      (tailRotation R) z := by
  unfold graphBraneChordOrientation graphBraneProductOrientation
  exact isOrientationPreservingAt_reindex (isOrientationPreservingAt_reindex
    (isOrientationPreservingAt_fintypePi_sphereRotation (fun e ↦ R (e, false)) z) _) _

/-- **The ordered intersection determinant of every selected antidiagonal chord is positive.** -/
theorem roundGraphHeight_edgeSelf_intersectionDeterminant_pos [Nonempty (Dart E)]
    (g : HamiltonianChord (roundGraphHeightPairData G φ (some .edge) (some .edge))
      (V2.decoratedLabels G (some .edge)) (V2.decoratedLabels G (some .edge))) :
    0 < roundGraphHeightChordIntersectionDeterminant G φ (some .edge) (some .edge) g := by
  classical
  have hne := roundGraphHeightChordIntersectionDeterminant_ne_zero G φ (some .edge) (some .edge) g
  refine lt_of_le_of_ne ?_ hne.symm
  set A := roundGraphHeightAxes G φ (some .edge) (some .edge)
  have hvf := roundGraphHeightPairData_vectorField G φ (some .edge) (some .edge)
  set R : Dart E → SO₃ := fun d ↦ sphereHeightRotation (A d) (1 - 0)
  set S : Dart E → SO₃ := fun d ↦ sphereHeightRotation (A d) (0 - 1)
  have h01 : chordFlow (roundGraphHeightPairData G φ (some .edge) (some .edge)) 0 1 =
      ⇑(TiltedTorus.productRotation R) :=
    chordFlow_eq_productRotation_of_height _ A hvf 0 1
  have h10 : chordFlow (roundGraphHeightPairData G φ (some .edge) (some .edge)) 1 0 =
      ⇑(TiltedTorus.productRotation S) :=
    chordFlow_eq_productRotation_of_height _ A hvf 1 0
  have hSR : ∀ d, S d * R d = 1 := fun d ↦ by
    simp only [S, R]
    rw [show (0 : ℝ) - 1 = -(1 - 0) by ring]
    exact sphereHeightRotation_neg_mul _ _
  have hflow := roundGraphHeightChordParam_flow G φ (some .edge) (some .edge) g
  rw [h01] at hflow
  have hx := roundGraphHeightChordLowerParam_image G φ (some .edge) (some .edge) g
  unfold roundGraphHeightChordIntersectionDeterminant roundGraphHeightChordLowerFrame
    roundGraphHeightChordUpperFrame
  dsimp only
  rw [h10]
  exact edgeChordPairing_det_nonneg (graphBraneChordOrientation G φ .edge) R S hSR
    (graphBraneChordOrientation_edge_tailRotation G φ R) _ _ hflow _
    (graphBraneChordPositiveBasis_orientation G φ .edge _) _
    (graphBraneChordPositiveBasis_orientation G φ .edge _) _ hx

/-- **The two chords of an edge.** The chord start of every selected antidiagonal chord has, on
the tail dart of each edge `e`, a fixed point of the relative rotation
`Q_e = exp(-A_{(e,1)}) exp(A_{(e,0)})` of the time-one height map: one of the two antipodal fixed
points of `Q_e`, the critical points (indices `0` and `2`) of the height along its axis. -/
theorem roundGraphHeight_edgeSelf_chordStart_fixed
    (g : HamiltonianChord (roundGraphHeightPairData G φ (some .edge) (some .edge))
      (V2.decoratedLabels G (some .edge)) (V2.decoratedLabels G (some .edge))) (e : E) :
    TorusLune.rotationLinear
        (sphereHeightRotation (roundGraphHeightAxes G φ (some .edge) (some .edge) (e, true)) (0 - 1) *
          sphereHeightRotation (roundGraphHeightAxes G φ (some .edge) (some .edge) (e, false))
            (1 - 0)) ((g.val chordStart (e, false) : UnitSphere) : Vec3) =
      ((g.val chordStart (e, false) : UnitSphere) : Vec3) := by
  set A := roundGraphHeightAxes G φ (some .edge) (some .edge)
  have hvf := roundGraphHeightPairData_vectorField G φ (some .edge) (some .edge)
  have h01 : chordFlow (roundGraphHeightPairData G φ (some .edge) (some .edge)) 0 1 =
      ⇑(TiltedTorus.productRotation fun d ↦ sphereHeightRotation (A d) (1 - 0)) :=
    chordFlow_eq_productRotation_of_height _ A hvf 0 1
  have hflow := roundGraphHeightChordParam_flow G φ (some .edge) (some .edge) g
  rw [h01] at hflow
  have h := relativeRotation_apply_lowerParam (fun d ↦ sphereHeightRotation (A d) (1 - 0))
    (fun d ↦ sphereHeightRotation (A d) (0 - 1)) (fun d ↦ by
      rw [show (0 : ℝ) - 1 = -(1 - 0) by ring]
      exact sphereHeightRotation_neg_mul _ _) _ _ hflow e
  rw [← roundGraphHeightChordLowerParam_image G φ (some .edge) (some .edge) g]
  exact h

/-- **Every chord of the selected antidiagonal height pair has geometric degree `0`.** -/
theorem roundGraphHeight_edgeSelf_geometricDegree
    (g : HamiltonianChord (roundGraphHeightPairData G φ (some .edge) (some .edge))
      (V2.decoratedLabels G (some .edge)) (V2.decoratedLabels G (some .edge))) :
    roundGraphHeightChordGeometricDegree G φ (some .edge) (some .edge) g = 0 := by
  classical
  unfold roundGraphHeightChordGeometricDegree
  split_ifs with h
  · simp only [Native.StripAnalysis.orientedIntersectionDegree,
      roundGraphHeight_edgeSelf_intersectionDeterminant_pos G φ g, ↓reduceIte]
  · rfl

/-- **Spec field `edgeSelfDegree`** of the selected geometry `D⋆ a`, for every seed parameter:
every edge self generator has degree `0`. -/
theorem selectedGeometry_edgeSelfDegree (a : V5.Native.HamiltonianSeedParameters)
    (g : (selectedGeometry G φ a).Generators (some .edge) (some .edge)) :
    (selectedGeometry G φ a).degree (some .edge) (some .edge) g = 0 :=
  roundGraphHeight_edgeSelf_geometricDegree G φ _

/-- **The specification of `D⋆ a` from its three count parities.** Every other field, including
`edgeSelfDegree`, is proved. Intermediate result: the three count parity fields are open. -/
theorem selectedGeometrySpec_of_countParities (a : V5.Native.HamiltonianSeedParameters)
    (hR : ∀ fR : V3.PositiveRigidFiniteness (selectedGeometry G φ a),
      V3.CountParity (selectedGeometry G φ a) fR)
    (hS : ∀ fS : V3.PositiveRigidFiniteness
        (V2.pullbackGeometry (selectedGeometry G φ a) (some : V2.Label → Option V2.Label)),
      V3.CountParity
        (V2.pullbackGeometry (selectedGeometry G φ a) (some : V2.Label → Option V2.Label)) fS)
    (hT : ∀ fT : V3.PositiveRigidFiniteness
        (V2.pullbackGeometry (selectedGeometry G φ a) (fun _ : Unit ↦ (none : Option V2.Label))),
      V3.CountParity
        (V2.pullbackGeometry (selectedGeometry G φ a) (fun _ : Unit ↦ (none : Option V2.Label)))
        fT) :
    SelectedGeometrySpec G (selectedGeometry G φ a) :=
  selectedGeometrySpec_of_open_fields G φ a (selectedGeometry_edgeSelfDegree G φ a) hR hS hT

end JainFirst.Unconditional.Polygon.EdgeDegree
