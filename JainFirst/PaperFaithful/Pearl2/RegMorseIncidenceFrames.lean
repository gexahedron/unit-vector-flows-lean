module

public import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.TrineBoundary
import all JainFirst.TrineTopology
import all JainFirst.TrineRotatedDiscs
import all JainFirst.TrineHolomorphicDisc
import all JainFirst.Floer.Disc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Actual axial triangle boundaries in the projective Morse coordinates

Normalize the first boundary evaluation of each literal cyclic disc to the
identity trine frame by an actual physical target rotation. The affine
quaternion-projector formula then identifies the coordinates controlling
intersection with the Morse flag. These are identities of the actual boundary
maps, before any native pearl incidence comparison.
-/

public noncomputable section

open Function Matrix Metric Set TauCeti WithLp
open JainFirst.Floer
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

namespace Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- CE03/AD03, adaptation. The actual boundary evaluation of the literal
cyclic J0 triangle representative, with its integral class retained. -/
@[expose] def referenceBoundary (i : Fin 3) (w : Circle) : triangle :=
  (triangleReferenceMarkedDisc i).map.val.eval
    ⟨w, mem_sphere_zero_iff_norm.2 w.norm_coe⟩

/-- CE03/AD03, adaptation. The reference boundary is literally the cyclic
model in the round sphere coordinates. -/
theorem referenceBoundary_val (i : Fin 3) (w : Circle) :
    (referenceBoundary i w).val = riemannTrineToRound (rotatedTrineDisc i w) :=
  triangleReferenceMarkedDisc_apply i w

private theorem roundBoundary_second (w : Circle) :
    ofLp ((roundTrineBoundary w).val.2.1 : Vec3) =
      ![(Real.sqrt 3 / 2) * (w : ℂ).re,
        -(Real.sqrt 3 / 2) * (w : ℂ).im, -(1 / 2)] := by
  have h := congrArg (ofLp (p := 2))
    (JainFirst.frameSecond_frameOfTrine (roundTrineBoundary w))
  change ofLp ((-(1 / 2) : ℝ) • ((roundTrineBoundary w).val.1 : Vec3) +
    (Real.sqrt 3 / 2) • ((Real.sqrt 3)⁻¹ •
      (((roundTrineBoundary w).val.1 : Vec3) +
        (2 : ℝ) • ((roundTrineBoundary w).val.2.1 : Vec3)))) = _ at h
  rw [ofLp_add, ofLp_smul, ofLp_smul, JainFirst.boundaryFrame_first,
    JainFirst.boundaryFrame_second] at h
  rw [← h]
  ext j
  fin_cases j <;> simp [smul_eq_mul]

private theorem roundBoundary_third (w : Circle) :
    ofLp ((roundTrineBoundary w).val.2.2 : Vec3) =
      ![-(Real.sqrt 3 / 2) * (w : ℂ).re,
        (Real.sqrt 3 / 2) * (w : ℂ).im, -(1 / 2)] := by
  have h := congrArg (ofLp (p := 2)) (JainFirst.trineSum (roundTrineBoundary w))
  rw [ofLp_add, ofLp_add, ofLp_zero, JainFirst.boundaryFrame_first,
    roundBoundary_second] at h
  ext j
  have hj := congrFun h j
  fin_cases j <;> simp at hj ⊢ <;> linarith

private theorem referenceBoundary_first (i : Fin 3) (w : Circle) :
    ofLp ((referenceBoundary i w).val.1 : Vec3) =
      ![![0, 0, 1],
        ![-(Real.sqrt 3 / 2) * (w : ℂ).re,
          (Real.sqrt 3 / 2) * (w : ℂ).im, -(1 / 2)],
        ![(Real.sqrt 3 / 2) * (w : ℂ).re,
          -(Real.sqrt 3 / 2) * (w : ℂ).im, -(1 / 2)]] i := by
  rw [referenceBoundary_val]
  fin_cases i
  · exact JainFirst.boundaryFrame_first w
  · exact roundBoundary_third w
  · exact roundBoundary_second w

private theorem referenceBoundary_second (i : Fin 3) (w : Circle) :
    ofLp ((referenceBoundary i w).val.2.1 : Vec3) =
      ![![(Real.sqrt 3 / 2) * (w : ℂ).re,
          -(Real.sqrt 3 / 2) * (w : ℂ).im, -(1 / 2)],
        ![0, 0, 1],
        ![-(Real.sqrt 3 / 2) * (w : ℂ).re,
          (Real.sqrt 3 / 2) * (w : ℂ).im, -(1 / 2)]] i := by
  rw [referenceBoundary_val]
  fin_cases i
  · exact roundBoundary_second w
  · exact JainFirst.boundaryFrame_first w
  · exact roundBoundary_third w

/-- CE03/AD03, adaptation. The exact SO3 frame of each actual cyclic boundary,
with the sphere and Pauli coordinate conventions fixed by the integrated model. -/
theorem referenceBoundary_frame (i : Fin 3) (w : Circle) :
    (trineHomeomorphSO3 (referenceBoundary i w) : Matrix (Fin 3) (Fin 3) ℝ) =
      ![!![0, (w : ℂ).re, (w : ℂ).im;
          0, -(w : ℂ).im, (w : ℂ).re;
          1, 0, 0],
        !![-(Real.sqrt 3 / 2) * (w : ℂ).re, -(w : ℂ).re / 2, (w : ℂ).im;
          (Real.sqrt 3 / 2) * (w : ℂ).im, (w : ℂ).im / 2, (w : ℂ).re;
          -(1 / 2), Real.sqrt 3 / 2, 0],
        !![(Real.sqrt 3 / 2) * (w : ℂ).re, -(w : ℂ).re / 2, (w : ℂ).im;
          -(Real.sqrt 3 / 2) * (w : ℂ).im, (w : ℂ).im / 2, (w : ℂ).re;
          -(1 / 2), -(Real.sqrt 3 / 2), 0]] i := by
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [coe_trineHomeomorphSO3_apply, ofLp_smul, ofLp_add, ofLp_smul,
    referenceBoundary_first, referenceBoundary_second]
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, cross_apply, smul_eq_mul] <;>
    field_simp [hr] <;>
    nlinarith [congrArg (fun t : ℝ ↦ t * (w : ℂ).re) hs,
      congrArg (fun t : ℝ ↦ t * (w : ℂ).im) hs]

/-- CE01/AD03, construction-existence. The actual target rotation that sends
the reference first evaluation to the identity trine frame. -/
@[expose] def normalizeRotation (i : Fin 3) : TriangleRotationGroup :=
  SU2.psuEquivSO3.symm ((trineHomeomorphSO3 (referenceBoundary i 1))⁻¹)

/-- CE01/AD03, construction-existence. The literal actual disc, rotated in
the target so that all three classes have the same first evaluation. -/
@[expose] def axialDisc (i : Fin 3) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
  triangleRotatedReference i (normalizeRotation i)

/-- CE03/AD03, adaptation. The actual boundary of the physically normalized
disc, without a chosen projective lift or a source half-angle. -/
@[expose] def axialBoundary (i : Fin 3) (w : Circle) : triangle :=
  triangleProjectiveRotationPoint (normalizeRotation i) (referenceBoundary i w)

/-- CE03/AD03, adaptation. The axial boundary is the actual boundary evaluation
of the actual holomorphic disc in its specified relative class. -/
theorem axialBoundary_eval (i : Fin 3) (w : Circle) :
    axialBoundary i w = (axialDisc i).map.val.eval
      ⟨w, mem_sphere_zero_iff_norm.2 w.norm_coe⟩ := by
  apply Subtype.ext
  exact (congrArg (triangleProjectiveRotation (normalizeRotation i))
    (referenceBoundary_val i w)).trans
      (triangleRotatedReference_apply i (normalizeRotation i) w).symm

/-- CE03/AD03, adaptation. All three actual axial boundaries start at the
same actual triangle point, the identity SO3 frame. -/
theorem axialBoundary_one (i : Fin 3) :
    axialBoundary i 1 = trineHomeomorphSO3.symm 1 := by
  apply trineHomeomorphSO3.injective
  rw [axialBoundary, trineHomeomorphSO3_triangleProjectiveRotationPoint,
    normalizeRotation, ContinuousMulEquiv.apply_symm_apply, inv_mul_cancel,
    Homeomorph.apply_symm_apply]

private theorem coe_so3_inv (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ).transpose := rfl

/-- CE03/AD03, adaptation. The actual normalized boundary frame is the
reference frame multiplied on the left by its first-value transpose. -/
theorem axialBoundary_frame (i : Fin 3) (w : Circle) :
    (trineHomeomorphSO3 (axialBoundary i w) : Matrix (Fin 3) (Fin 3) ℝ) =
      (trineHomeomorphSO3 (referenceBoundary i 1) : Matrix (Fin 3) (Fin 3) ℝ).transpose *
        (trineHomeomorphSO3 (referenceBoundary i w) : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [axialBoundary, trineHomeomorphSO3_triangleProjectiveRotationPoint,
    normalizeRotation, ContinuousMulEquiv.apply_symm_apply]
  change ((((trineHomeomorphSO3 (referenceBoundary i 1))⁻¹ :
      specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (trineHomeomorphSO3 (referenceBoundary i w) : Matrix (Fin 3) (Fin 3) ℝ)) = _
  rw [coe_so3_inv]

/-- CE03/AD03, adaptation. The actual quaternion projector of every axial
boundary has real coordinate square `(1 + Re w)/2`; its first imaginary
coordinate vanishes identically. These are global source-circle identities. -/
theorem axialBoundary_projector_coordinates (i : Fin 3) (w : Circle) :
    Projectivization.projector (projectiveTrineHomeomorph.symm (axialBoundary i w)) 0 0 =
        (1 + (w : ℂ).re) / 2 ∧
      Projectivization.projector (projectiveTrineHomeomorph.symm (axialBoundary i w)) 1 1 =
        0 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [← quaternionProjectorOfRotation_trine, axialBoundary_frame,
    referenceBoundary_frame]
  constructor <;> fin_cases i <;>
    simp [quaternionProjectorOfRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [congrArg (fun t : ℝ ↦ t * (w : ℂ).re) hs,
      congrArg (fun t : ℝ ↦ t * (w : ℂ).im) hs]

/-- CE03/AD03, adaptation. The pure imaginary homogeneous coordinates of
the three actual axial antipodes, in the integrated Pauli convention. -/
@[expose] def axialAxis (i : Fin 3) : Fin 4 → ℝ :=
  ![![0, 0, 0, 1],
    ![0, 0, Real.sqrt 3 / 2, -(1 / 2)],
    ![0, 0, -(Real.sqrt 3 / 2), -(1 / 2)]] i

/-- CE03/AD03, adaptation. Each displayed actual axial antipode is a
nonzero homogeneous vector, independently of any quotient choice. -/
theorem axialAxis_ne_zero (i : Fin 3) : axialAxis i ≠ 0 := by
  intro h
  have h₃ := congrFun h 3
  fin_cases i <;> norm_num [axialAxis] at h₃

/-- CE03/AD03, adaptation. At the antipodal boundary mark, the actual
projective inverse is the displayed pure imaginary axis line. -/
theorem axialBoundary_antipode (i : Fin 3) :
    projectiveTrineHomeomorph.symm (axialBoundary i (-1)) =
      Projectivization.mk ℝ (axialAxis i) (axialAxis_ne_zero i) := by
  apply Projectivization.projector_injective
  rw [Projectivization.projector_mk, ← quaternionProjectorOfRotation_trine,
    axialBoundary_frame, referenceBoundary_frame, referenceBoundary_frame]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ∀ j : Fin 3, axialAxis j ⬝ᵥ axialAxis j = 1 := by
    intro j
    fin_cases j <;> simp [axialAxis, dotProduct, Fin.sum_univ_four] <;> nlinarith
  ext j k
  rw [rankOneProjector_apply, hn, div_one]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [quaternionProjectorOfRotation, Matrix.mul_apply, Fin.sum_univ_three, axialAxis] <;> nlinarith

private theorem circle_re_eq_neg_one_iff (w : Circle) :
    (w : ℂ).re = -1 ↔ w = -1 := by
  constructor
  · intro h
    have hn := w.normSq_coe
    rw [Complex.normSq_apply, h] at hn
    have hi₂ : (w : ℂ).im ^ 2 = 0 := by nlinarith
    have hi : (w : ℂ).im = 0 := sq_eq_zero_iff.1 hi₂
    apply Subtype.ext
    apply Complex.ext <;> simp [h, hi]
  · rintro rfl
    simp

/-- CE03/AD03, adaptation. Vanishing of the real homogeneous coordinate
of an actual axial boundary occurs at exactly the antipodal source mark. -/
theorem axialBoundary_not_mem_affineOpen_zero_iff (i : Fin 3) (w : Circle) :
    projectiveTrineHomeomorph.symm (axialBoundary i w) ∉
        Projectivization.affineOpen 0 ↔ w = -1 := by
  rw [← Projectivization.projector_apply_self_eq_zero_iff,
    (axialBoundary_projector_coordinates i w).1]
  constructor
  · intro h
    exact (circle_re_eq_neg_one_iff w).1 (by linarith)
  · rintro rfl
    norm_num

/-- CE03/AD03, adaptation. The first imaginary homogeneous coordinate of
the actual axial boundaries vanishes on the entire source circle. -/
theorem axialBoundary_not_mem_affineOpen_one (i : Fin 3) (w : Circle) :
    projectiveTrineHomeomorph.symm (axialBoundary i w) ∉
      Projectivization.affineOpen 1 :=
  Projectivization.projector_apply_self_eq_zero_iff.1
    (axialBoundary_projector_coordinates i w).2

end Incidence

end JainFirst.PaperFaithful.Pearl2
