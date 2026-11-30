module

public import JainFirst.TrineTopology
public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The projective topology of the rotation group

The sphere in the real quaternions is homeomorphic to `SU(2)`. The fibres of the
adjoint map to `SO(3)` consist of antipodal points. This identifies the rotation group
with the real projective space used in Tau Ceti's cellular calculations.
-/

public section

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

/-- The ordered trine is homeomorphic to three-dimensional real projective space. -/
noncomputable def trineHomeomorphRealProjectiveThree : TrineLevel ≃ₜ RealProjectiveSpace 3 :=
  trineHomeomorphSO3.trans realProjectiveThreeHomeomorphSpecialOrthogonal.symm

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

/-- The characteristic-two cohomology of a space identified with real projective three-space
is one-dimensional from degree zero through three, and zero in higher degrees. -/
theorem finrank_singularCohomology_of_realProjectiveThree (e : X ≃ₜ RealProjectiveSpace 3)
    {K : Type} [Field K]
    (hK : (2 : K) = 0) (d : ℕ) :
    Module.finrank K ((TopCat.of X).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) d) = if d ≤ 3 then 1 else 0 := by
  let h := e.toHomotopyEquiv.singularCohomologyIso (ModuleCat.of K K) K (ModuleCat.of K K) d
  rw [← h.toLinearEquiv.finrank_eq]
  exact RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero hK d

/-- Cohomology above degree three vanishes in characteristic two. -/
theorem subsingleton_singularCohomology_of_realProjectiveThree (e : X ≃ₜ RealProjectiveSpace 3)
    {K : Type} [Field K]
    (hK : (2 : K) = 0) {d : ℕ} (hd : 3 < d) :
    Subsingleton ((TopCat.of X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d) := by
  let h := e.toHomotopyEquiv.singularCohomologyIso (ModuleCat.of K K) K (ModuleCat.of K K) d
  let : Subsingleton ((TopCat.of (RealProjectiveSpace 3)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) d) :=
    RealProjectiveSpace.subsingleton_singularCohomology_of_lt (.inl hK) _ hd
  exact h.toLinearEquiv.toEquiv.symm.subsingleton

/-- The multiplicative group of an algebraically closed field is divisible, hence an
injective abelian group. -/
theorem injective_units_module (K : Type) [Field K] [IsAlgClosed K] :
    Injective (ModuleCat.of ℤ (Additive Kˣ)) := by
  let : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : K) (Nat.pos_of_ne_zero hn)
    have hz₀ : z ≠ 0 := fun h ↦ a.toMul.ne_zero (by simpa [h, hn] using hz.symm)
    refine ⟨Additive.ofMul (Units.mk0 z hz₀), ?_⟩
    change (Units.mk0 z hz₀) ^ n = a.toMul
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hz)
  let : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  exact Module.injective_object_of_injective_module
    (inj := (Module.Baer.of_divisible (Additive Kˣ)).injective)

private theorem zero_of_two_nsmul_units {K : Type} [Field K] [CharP K 2] {u : Additive Kˣ}
    (hu : (2 : ℕ) • u = 0) : u = 0 := by
  change u.toMul ^ 2 = 1 at hu
  change u.toMul = 1
  apply Units.ext
  apply CharTwo.sq_injective
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow] using
    congrArg (fun z : Kˣ ↦ (z : K)) hu

/-- The first two cohomology groups with coefficients in the underlying multiplicative group
of an algebraically closed field of characteristic two vanish on real projective three-space. -/
theorem subsingleton_singularCohomology_units_of_realProjectiveThree
    (e : X ≃ₜ RealProjectiveSpace 3) (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (d : ℕ) (hd : d = 1 ∨ d = 2) :
    Subsingleton ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (Additive Kˣ)) d) := by
  let H (i : ℕ) := ((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)
  let M := ModuleCat.of ℤ (Additive Kˣ)
  let : Injective M := injective_units_module K
  let kr := (TopCat.of X).singularKroneckerEquiv (R := ModuleCat.of ℤ ℤ) (M := M) ℤ d
  let : Subsingleton (H d ⟶ M) := by
    rcases hd with rfl | rfl
    · let e₁ := singularHomologyOneIntOfRealProjectiveThree e
      have hkill (x : H 1) : (2 : ℕ) • x = 0 := by
        apply e₁.injective
        rw [map_nsmul, map_zero]
        exact (by decide : ∀ z : ZMod 2, (2 : ℕ) • z = 0) (e₁ x)
      have hzero (f : H 1 ⟶ M) : f = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (f.hom x : Additive Kˣ) = 0
        apply zero_of_two_nsmul_units
        simpa only [map_nsmul, map_zero] using congrArg f.hom (hkill x)
      exact ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩
    · exact ⟨(isZero_singularHomologyTwoInt_of_realProjectiveThree e).eq_of_src⟩
  exact kr.toEquiv.subsingleton

end Homology

end JainFirst
