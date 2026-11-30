module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrine
public import JainFirst.Floer.V5.Cards.Morse3Transport
public import JainFirst.Floer.V5.Cards.Morse3Projective
public import TauCeti.Geometry.Manifold.Projectivization.Projector
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrine
import all JainFirst.ProjectiveTrine
import all JainFirst.TrineTopology
import all TauCeti.RepresentationTheory.SU2.Adjoint
import all TauCeti.Geometry.Manifold.Projectivization.Projector
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp

/-!
# The smooth inverse of the actual projective-to-trine map

Recover the real rank-one quaternion projector by affine-linear expressions in
the actual Pauli rotation entries. The existing smooth projector embedding then
tests smoothness of the inverse without a square-root choice or an SO3 manifold.
The matrix conventions below are the actual quaternion-to-complex/Pauli ones,
including their permutation of the three imaginary quaternion coordinates.
-/

public noncomputable section

open Function Matrix Metric Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization Quaternion
open scoped Matrix.Norms.Elementwise

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- CE03/LI02/AD04, adaptation. The quaternion rank-one projector recovered from an
actual Pauli rotation. This is an affine-linear matrix map, not a chosen inverse
quaternion or an assumed smooth lift. -/
@[expose] def quaternionProjectorOfRotation (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 + R 0 0 + R 1 1 + R 2 2) / 4, (R 0 1 - R 1 0) / 4,
      (R 2 0 - R 0 2) / 4, (R 1 2 - R 2 1) / 4;
    (R 0 1 - R 1 0) / 4, (1 - R 0 0 - R 1 1 + R 2 2) / 4,
      (R 1 2 + R 2 1) / 4, (R 0 2 + R 2 0) / 4;
    (R 2 0 - R 0 2) / 4, (R 1 2 + R 2 1) / 4,
      (1 - R 0 0 + R 1 1 - R 2 2) / 4, (R 0 1 + R 1 0) / 4;
    (R 1 2 - R 2 1) / 4, (R 0 2 + R 2 0) / 4,
      (R 0 1 + R 1 0) / 4, (1 + R 0 0 - R 1 1 - R 2 2) / 4]

private theorem contDiff_quaternionProjectorOfRotation :
    ContDiff ℝ ∞ quaternionProjectorOfRotation := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [quaternionProjectorOfRotation] <;> fun_prop

private theorem quaternionProjectorOfRotation_sphere
    (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    quaternionProjectorOfRotation
      (SU2.toSO3 (JainFirst.sphereSU2 u) : Matrix (Fin 3) (Fin 3) ℝ) =
        rankOneProjector (WithLp.ofLp u.val) := by
  have hu : WithLp.ofLp u.val ⬝ᵥ WithLp.ofLp u.val = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) (mem_sphere_zero_iff_norm.mp u.property)
    rw [EuclideanSpace.real_norm_sq_eq, one_pow] at h
    simpa only [dotProduct, pow_two] using h
  have hu' := hu
  simp only [dotProduct, Fin.sum_univ_four] at hu'
  ext i j
  rw [rankOneProjector_apply, hu, div_one]
  fin_cases i <;> fin_cases j <;>
    simp [quaternionProjectorOfRotation, SU2.coe_toSO3, pauliRotation_entry,
      Submonoid.coe_inclusion, JainFirst.sphereSU2_matrix, Quaternion.toComplexMatrix_apply,
      Quaternion.linearIsometryEquivTuple_symm_apply, pauliCoord_apply, pauli_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [hu']

/-- CE03/LI02/AD04, adaptation. The reconstructed matrix is exactly the actual
projective rank-one projector for every homogeneous-coordinate point. -/
theorem quaternionProjectorOfRotation_projective (p : ℙ ℝ (Fin 4 → ℝ)) :
    quaternionProjectorOfRotation
      (projectiveRotationHomeomorph p : Matrix (Fin 3) (Fin 3) ℝ) = projector p := by
  obtain ⟨u, hu⟩ := RealProjectiveSpace.mk_surjective 3
    ((RealProjectiveSpace.homeomorphProjectivization 3).symm p)
  have hp : (RealProjectiveSpace.homeomorphProjectivization 3)
      (RealProjectiveSpace.mk 3 u) = p := by rw [hu]; simp
  have hrot : projectiveRotationHomeomorph p = SU2.toSO3 (JainFirst.sphereSU2 u) := by
    change realProjectiveThreeHomeomorphSpecialOrthogonal
      ((RealProjectiveSpace.homeomorphProjectivization 3).symm p) = _
    rw [← hu]
    simp only [realProjectiveThreeHomeomorphSpecialOrthogonal,
      Equiv.toHomeomorphOfContinuousClosed_apply, Equiv.ofBijective_apply,
      RealProjectiveSpace.lift_mk, JainFirst.sphereToRotation, Function.comp_apply]
  rw [hrot, ← hp, RealProjectiveSpace.homeomorphProjectivization_mk, projector_mk]
  exact quaternionProjectorOfRotation_sphere u

private theorem contDiff_frameCompletion :
    ContDiff ℝ ∞ (fun v : Fin 2 → Fin 3 → ℝ ↦
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (v 0) (v 1)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, cross_apply] <;> fun_prop

/-- CE03/LI02/AD04, adaptation. The actual rotation matrix of a trine is smooth in
the actual trine regular-level manifold, through its smooth two-frame map. -/
theorem contMDiff_trineRotationMatrix :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun p : TrineLevel ↦ (trineHomeomorphSO3 p : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hf := (contMDiff_coe_stiefel Vec3 2).comp trineDiffeomorphStiefel.contMDiff
  have hv : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 3 → ℝ) ∞
      (fun p : TrineLevel ↦ fun i ↦ WithLp.ofLp ((trineDiffeomorphStiefel p).val i)) :=
    contMDiff_pi_module_iff.2 fun i ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff.comp
      (contMDiff_pi_module_iff.1 hf i)
  simpa only [trineHomeomorphSO3, trineHomeomorphStiefel, Homeomorph.trans_apply,
    coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_apply, Diffeomorph.coe_toHomeomorph,
    Function.comp_def] using
    contDiff_frameCompletion.contMDiff.comp hv

private theorem projectiveRotation_trineInverse (p : TrineLevel) :
    projectiveRotationHomeomorph (projectiveTrineHomeomorph.symm p) = trineHomeomorphSO3 p := by
  simp [projectiveTrineHomeomorph, projectiveFrameHomeomorph, projectiveRotationHomeomorph,
    trineHomeomorphSO3, trineHomeomorphStiefel]

/-- CE03/LI02/AD04, adaptation. The actual inverse project's rank-one projector is
an affine-linear expression in the actual trine rotation matrix. -/
theorem quaternionProjectorOfRotation_trine (p : TrineLevel) :
    quaternionProjectorOfRotation (trineHomeomorphSO3 p : Matrix (Fin 3) (Fin 3) ℝ) =
      projector (projectiveTrineHomeomorph.symm p) := by
  rw [← projectiveRotation_trineInverse]
  exact quaternionProjectorOfRotation_projective _

/-- CE03/LI02/AD04, adaptation. The actual inverse of the projective/trine
homeomorphism is smooth, tested through the existing smooth projector embedding. -/
theorem contMDiff_projectiveTrineHomeomorph_symm :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ projectiveTrineHomeomorph.symm := by
  apply (Projectivization.isSmoothEmbedding_projector (n := 3) (r := ∞)
    (by simp)).contMDiff_iff_comp.2
  have hQ := contDiff_quaternionProjectorOfRotation.contMDiff.comp contMDiff_trineRotationMatrix
  have he : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 × Fin 4 → ℝ) ∞
      (fun p : TrineLevel ↦ fun q : Fin 4 × Fin 4 ↦
        quaternionProjectorOfRotation (trineHomeomorphSO3 p) q.1 q.2) :=
    contMDiff_pi_module_iff.2 fun q ↦
      contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 hQ q.1) q.2
  convert he using 1
  funext p q
  exact (congrFun₂ (quaternionProjectorOfRotation_trine p) q.1 q.2).symm

/-- CE01/CE03/LI02, construction-existence. An actual diffeomorphism between
the homogeneous-coordinate RP3 manifold and the actual trine regular level. -/
@[expose] def projectiveTrineDiffeomorph :
    ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ TrineLevel where
  toFun := projectiveTrineHomeomorph
  invFun := projectiveTrineHomeomorph.symm
  left_inv := projectiveTrineHomeomorph.symm_apply_apply
  right_inv := projectiveTrineHomeomorph.apply_symm_apply
  contMDiff_toFun := contMDiff_projectiveTrineHomeomorph
  contMDiff_invFun := contMDiff_projectiveTrineHomeomorph_symm

/-- CE01/LI02, construction-existence. The actual explicit RP3 Morse function
transported to the actual trine through the constructed diffeomorphism. -/
@[expose] def trineProjectiveMorseFunction : TrineLevel → ℝ :=
  Floer.V5.Morse3.rp3Function ∘ projectiveTrineDiffeomorph.symm

/-- CE03/LI02/AD04, adaptation. Every actual adapted RP3 field pulls back to an
adapted field of the transported actual trine Morse function. -/
theorem trineProjective_adapted_mpullback
    {X : (x : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}
    (hX : IsAdaptedPseudoGradient Floer.V5.Morse3.rp3Function X) :
    IsAdaptedPseudoGradient trineProjectiveMorseFunction
      (VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        projectiveTrineDiffeomorph.symm X) :=
  Floer.V5.Morse3.adapted_mpullback hX projectiveTrineDiffeomorph.symm

end JainFirst.PaperFaithful.Pearl2
