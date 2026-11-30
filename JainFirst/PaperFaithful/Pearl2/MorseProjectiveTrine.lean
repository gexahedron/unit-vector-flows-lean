module

public import JainFirst.ProjectiveTrine
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import all JainFirst.ProjectiveTrine
import all JainFirst.TrineTopology
import all TauCeti.RepresentationTheory.SU2.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp

/-!
# An actual smooth projective-to-trine homeomorphism

Use the existing antipodal-quotient/quaternion/SU2/SO3 homeomorphisms, then the
actual two-frame diffeomorphism of the trine. In homogeneous coordinates the
rotation matrix is the Pauli conjugation by a normalized quaternion, so its
entries are smooth away from the zero vector. This proves an actual smooth
direction of the existing homeomorphism, without declaring a smooth SO3 model.

Smoothness of the inverse, needed for a diffeomorphism and Morse-field transport,
is not asserted here. Its local quaternion-projector lift is the next bridge.
-/

public noncomputable section

open Function Matrix Metric Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization Quaternion
open scoped Matrix.Norms.Elementwise

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev ProjectiveSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- CE01/LI02, construction-existence. The existing actual homeomorphism from
homogeneous-coordinate RP3 to the actual rotation group. -/
@[expose] def projectiveRotationHomeomorph :
    ℙ ℝ (Fin 4 → ℝ) ≃ₜ specialOrthogonalGroup (Fin 3) ℝ :=
  (RealProjectiveSpace.homeomorphProjectivization 3).symm.trans
    realProjectiveThreeHomeomorphSpecialOrthogonal

/-- CE01/LI02, construction-existence. The actual two-frame homeomorphism,
using the already established quaternion and cross-product identifications. -/
@[expose] def projectiveFrameHomeomorph : ℙ ℝ (Fin 4 → ℝ) ≃ₜ stiefel Vec3 2 :=
  projectiveRotationHomeomorph.trans stiefelTwoHomeomorphSpecialOrthogonalGroup.symm

/-- CE01/LI02, construction-existence. The actual projective-to-trine
homeomorphism. No smooth inverse is a field of this definition. -/
@[expose] def projectiveTrineHomeomorph : ℙ ℝ (Fin 4 → ℝ) ≃ₜ TrineLevel :=
  projectiveFrameHomeomorph.trans trineDiffeomorphStiefel.symm.toHomeomorph

private def normalizedProjectiveSphere (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    ProjectiveSphere :=
  ⟨‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (by simpa using hv))⟩

private def quaternionMatrixCoordinates (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 v))

private def normalizedQuaternionMatrix (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ‖WithLp.toLp 2 v‖⁻¹ • quaternionMatrixCoordinates v

private theorem sphereSU2_normalized_matrix (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    (JainFirst.sphereSU2 (normalizedProjectiveSphere v hv) : Matrix (Fin 2) (Fin 2) ℂ) =
      normalizedQuaternionMatrix v := by
  rw [JainFirst.sphereSU2_matrix]
  simp only [normalizedProjectiveSphere, normalizedQuaternionMatrix,
    quaternionMatrixCoordinates, map_smul]

private theorem projectiveRotationHomeomorph_mk (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    projectiveRotationHomeomorph (mk ℝ v hv) =
      SU2.toSO3 (JainFirst.sphereSU2 (normalizedProjectiveSphere v hv)) := by
  change realProjectiveThreeHomeomorphSpecialOrthogonal
    ((RealProjectiveSpace.homeomorphProjectivization 3).symm (mk ℝ v hv)) = _
  rw [RealProjectiveSpace.homeomorphProjectivization_symm_mk_eq_normalize]
  simp only [realProjectiveThreeHomeomorphSpecialOrthogonal,
    Equiv.toHomeomorphOfContinuousClosed_apply, Equiv.ofBijective_apply,
    RealProjectiveSpace.lift_mk, JainFirst.sphereToRotation,
    normalizedProjectiveSphere, Function.comp_apply]

private def pauliRotationCoordinates (v : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ pauliCoord (normalizedQuaternionMatrix v * pauli (Pi.single j 1) *
    star (normalizedQuaternionMatrix v)) i

private theorem pauliRotation_entry (U : Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 3) :
    pauliRotation U i j =
      pauliCoord ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli (Pi.single j 1) *
        star (U : Matrix (Fin 2) (Fin 2) ℂ)) i := by
  have h := congrFun (pauliRotation_mulVec U (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using h

/-- CE03/LI02/AD04, adaptation. The actual existing projective rotation map has the
normalized quaternion coordinate formula, with its actual Pauli conventions. -/
private theorem projectiveRotationHomeomorph_matrix_mk (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    (projectiveRotationHomeomorph (mk ℝ v hv) : Matrix (Fin 3) (Fin 3) ℝ) =
      pauliRotationCoordinates v := by
  ext i j
  rw [projectiveRotationHomeomorph_mk, SU2.coe_toSO3, pauliRotation_entry]
  change pauliCoord
    ((JainFirst.sphereSU2 (normalizedProjectiveSphere v hv) : Matrix (Fin 2) (Fin 2) ℂ) *
      pauli (Pi.single j 1) *
        star (JainFirst.sphereSU2 (normalizedProjectiveSphere v hv) :
          Matrix (Fin 2) (Fin 2) ℂ)) i = _
  rw [sphereSU2_normalized_matrix]
  rfl

private theorem contDiff_quaternionMatrixCoordinates :
    ContDiff ℝ ∞ quaternionMatrixCoordinates := by
  let L : ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    Quaternion.toComplexMatrix.toLinearMap.toContinuousLinearMap
  have h : ContDiff ℝ ∞ quaternionMatrixCoordinates := L.contDiff.comp
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff)
  exact h

private theorem contDiffOn_normalizedQuaternionMatrix :
    ContDiffOn ℝ ∞ normalizedQuaternionMatrix {v : Fin 4 → ℝ | v ≠ 0} := by
  have hnz (v : Fin 4 → ℝ) (hv : v ≠ 0) : WithLp.toLp 2 v ≠ 0 := by simpa using hv
  have hnorm : ContDiffOn ℝ ∞ (fun v : Fin 4 → ℝ ↦ ‖WithLp.toLp 2 v‖)
      {v : Fin 4 → ℝ | v ≠ 0} :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffOn.norm ℝ hnz
  exact (hnorm.inv fun v hv ↦ norm_ne_zero_iff.2 (hnz v hv)).smul
    contDiff_quaternionMatrixCoordinates.contDiffOn

private theorem contDiff_pauliConjugationCoordinates (j : Fin 3) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      pauliCoord (M * pauli (Pi.single j 1) * star M)) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  apply contDiff_pi.2
  intro i
  fin_cases i <;>
    norm_num [pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply] <;> fun_prop

private theorem contDiffOn_pauliRotationCoordinates :
    ContDiffOn ℝ ∞ pauliRotationCoordinates {v : Fin 4 → ℝ | v ≠ 0} := by
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  exact contDiffOn_pi.1
    ((contDiff_pauliConjugationCoordinates j).comp_contDiffOn
      contDiffOn_normalizedQuaternionMatrix) i

/-- CE03/LI02/AD04, adaptation. All actual rotation-matrix entries are smooth functions
on the native homogeneous-coordinate projective manifold. No SO3 manifold
structure or abstract smoothness hypothesis is used. -/
theorem contMDiff_projectiveRotationMatrix :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun p : ℙ ℝ (Fin 4 → ℝ) ↦
        (projectiveRotationHomeomorph p : Matrix (Fin 3) (Fin 3) ℝ)) :=
  Projectivization.contMDiff_of_contDiffOn_mk contDiffOn_pauliRotationCoordinates
    projectiveRotationHomeomorph_matrix_mk

/-- CE03/LI02/AD04, adaptation. The actual quaternion-to-two-frame homeomorphism is
smooth into the existing Stiefel regular-level manifold. -/
theorem contMDiff_projectiveFrameHomeomorph :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ)
      𝓘(ℝ, Fin (2 * Module.finrank ℝ Vec3 - Nat.choose (2 + 1) 2) → ℝ) ∞
      projectiveFrameHomeomorph := by
  have hc (j : Fin 3) : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞
      (fun p : ℙ ℝ (Fin 4 → ℝ) ↦
        WithLp.toLp 2 ((projectiveRotationHomeomorph p : Matrix (Fin 3) (Fin 3) ℝ).col j)) := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
    exact contMDiff_pi_module_iff.2 fun i ↦
      contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 contMDiff_projectiveRotationMatrix i) j
  have hval : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Vec3) ∞
      (fun p : ℙ ℝ (Fin 4 → ℝ) ↦ (projectiveFrameHomeomorph p).val) := by
    simp only [projectiveFrameHomeomorph, Homeomorph.trans_apply,
      coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply]
    apply contMDiff_pi_module_iff.2
    intro i
    fin_cases i
    · simpa only [Matrix.cons_val_zero, Fin.zero_eta] using hc 0
    · simpa only [Matrix.cons_val_one, Fin.mk_one, Matrix.cons_val_zero] using hc 1
  exact hval.codRestrict_stiefel (fun p ↦ (projectiveFrameHomeomorph p).property)

/-- CE03/LI02/AD04, adaptation. One actual smooth direction of the projective/trine
homeomorphism. This is not yet a smooth inverse or a Morse transport theorem. -/
theorem contMDiff_projectiveTrineHomeomorph :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ projectiveTrineHomeomorph :=
  trineDiffeomorphStiefel.symm.contMDiff.comp contMDiff_projectiveFrameHomeomorph

end JainFirst.PaperFaithful.Pearl2
