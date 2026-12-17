module

public import JainFirst.TrineTopologicalFrame
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-! Projective trine homology through the actual native carrier and ordinary
continuity. No trine regular-level, symplectic, disc, or cohomology import. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric TauCeti
open scoped Quaternion

namespace JainFirst

private noncomputable abbrev SphereFour := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The unit sphere in four real coordinates, read as unit quaternions and then as `SU(2)`. -/
private noncomputable def sphereSU2 : SphereFour ≃ₜ SU2 :=
  (Quaternion.linearIsometryEquivTuple.symm.unitSphereIsometryEquiv.toHomeomorph).trans
    (Quaternion.unitaryHomeomorphSphere.symm.trans
      Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.toHomeomorph)

private theorem sphereSU2_matrix (x : SphereFour) :
    (sphereSU2 x : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm x.val) := by
  simp [sphereSU2, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply]

private theorem sphereSU2_neg (x : SphereFour) :
    (sphereSU2 (-x) : Matrix (Fin 2) (Fin 2) ℂ) = -(sphereSU2 x : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sphereSU2_matrix, sphereSU2_matrix, coe_neg_sphere, map_neg, map_neg]

/-- The kernel calculation for the adjoint map, expressed as equality of two rotations. -/
private theorem toSO3_eq_iff (g h : SU2) :
    SU2.toSO3 g = SU2.toSO3 h ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) = (h : Matrix (Fin 2) (Fin 2) ℂ) ∨
      (g : Matrix (Fin 2) (Fin 2) ℂ) = -(h : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, SU2.toSO3_eq_one_iff]
  have hmul (z : Matrix (Fin 2) (Fin 2) ℂ) :
      (↑(g * h⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = z ↔ (g : Matrix (Fin 2) (Fin 2) ℂ) = z * h := by
    constructor
    · intro hz
      calc
        (g : Matrix (Fin 2) (Fin 2) ℂ) = ↑((g * h⁻¹) * h) := by simp
        _ = z * h := by rw [Submonoid.coe_mul, hz]
    · intro hz
      calc
        (↑(g * h⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = (z * h) * ↑h⁻¹ := by
          rw [Submonoid.coe_mul, hz]
        _ = z := by rw [mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, mul_one]
  simp only [hmul, neg_mul, one_mul]

private noncomputable def sphereToRotation :
    SphereFour → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  SU2.toSO3 ∘ sphereSU2

private theorem sphereToRotation_eq_iff (x y : SphereFour) :
    sphereToRotation x = sphereToRotation y ↔ x = y ∨ x = -y := by
  change SU2.toSO3 (sphereSU2 x) = SU2.toSO3 (sphereSU2 y) ↔ _
  rw [toSO3_eq_iff, ← sphereSU2_neg y]
  simp only [Subtype.coe_inj, sphereSU2.injective.eq_iff]

private theorem sphereToRotation_neg (x : SphereFour) :
    sphereToRotation (-x) = sphereToRotation x :=
  (sphereToRotation_eq_iff _ _).2 (Or.inr rfl)

/-- The adjoint map descends to a homeomorphism from real projective three-space to
the special orthogonal group in dimension three. -/
noncomputable def realProjectiveThreeHomeomorphSpecialOrthogonal :
    RealProjectiveSpace 3 ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let f := RealProjectiveSpace.lift 3 sphereToRotation sphereToRotation_neg
  have hf : Continuous f :=
    (RealProjectiveSpace.isQuotientMap_mk 3).continuous_iff.2
      ((SU2.continuous_toSO3.comp sphereSU2.continuous).congr fun x ↦
        (RealProjectiveSpace.lift_mk 3 sphereToRotation sphereToRotation_neg x).symm)
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective 3 a
    obtain ⟨y, rfl⟩ := RealProjectiveSpace.mk_surjective 3 b
    exact (RealProjectiveSpace.mk_eq_mk_iff 3 x y).2 ((sphereToRotation_eq_iff x y).1 (by
      simpa only [f, RealProjectiveSpace.lift_mk] using hab))
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨q, rfl⟩ := SU2.toSO3_surjective r
    obtain ⟨x, rfl⟩ := sphereSU2.surjective q
    exact ⟨RealProjectiveSpace.mk 3 x, RealProjectiveSpace.lift_mk 3 _ _ x⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap


/-- The native trine has the topology of RP³, without constructing its smooth atlas. -/
def trineTopologicalHomeomorphRealProjectiveThree : TrineLevel ≃ₜ RealProjectiveSpace 3 :=
  trineTopologicalHomeomorphSO3.trans realProjectiveThreeHomeomorphSpecialOrthogonal.symm

section Homology
variable {X : Type} [TopologicalSpace X]

/-- Integral first homology of a space identified with real projective three-space. -/
noncomputable def singularHomologyOneIntOfRealProjectiveThree (e : X ≃ₜ RealProjectiveSpace 3) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃ₗ[ℤ] ZMod 2 :=
  (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 1).toLinearEquiv.trans
    (RealProjectiveSpace.singularHomologyIntLinearEquivOfOdd odd_one (by decide))

/-- Integral second homology of a space identified with real projective three-space vanishes. -/
theorem isZero_singularHomologyTwoInt_of_realProjectiveThree (e : X ≃ₜ RealProjectiveSpace 3) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :=
  (RealProjectiveSpace.isZero_singularHomology_int_of_even (N := 3) (k := 2)
    (by decide) (by decide)).of_iso
    (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 2)


end Homology
end JainFirst
