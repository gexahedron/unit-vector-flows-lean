module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.J0MarkedSourceSlice

/-!
# The literal boundary discs through the top Morse point

A left diagonal rotation carries the actual axial discs to any specified
first evaluation point. The inverse quaternion projector computes the
coordinates required by the fixed output degree-two unstable flag.
-/

public noncomputable section

open Complex Function Matrix Metric Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.TopUnary

open Incidence FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The literal target rotation of the reference disc with prescribed first evaluation. -/
@[expose] def basedRotation (i : Fin 3) (q : TrineLevel) : TriangleRotationGroup :=
  SU2.psuEquivSO3.symm ((trineHomeomorphSO3 q) *
    ((trineHomeomorphSO3 (referenceBoundary i 1))⁻¹))

/-- The physical boundary of that normalized representative. -/
@[expose] def basedBoundary (i : Fin 3) (q : TrineLevel) (w : Circle) : TrineLevel :=
  triangleProjectiveRotationPoint (basedRotation i q) (referenceBoundary i w)

theorem basedBoundary_frame (i : Fin 3) (q : TrineLevel) (w : Circle) :
    trineHomeomorphSO3 (basedBoundary i q w) =
      trineHomeomorphSO3 q * trineHomeomorphSO3 (axialBoundary i w) := by
  rw [basedBoundary, axialBoundary, trineHomeomorphSO3_triangleProjectiveRotationPoint,
    trineHomeomorphSO3_triangleProjectiveRotationPoint, basedRotation, normalizeRotation,
    ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, mul_assoc]

theorem basedBoundary_one (i : Fin 3) (q : TrineLevel) : basedBoundary i q 1 = q := by
  apply trineHomeomorphSO3.injective
  rw [basedBoundary_frame, axialBoundary_one, Homeomorph.apply_symm_apply, mul_one]

theorem basedBoundary_eval (i : Fin 3) (q : TrineLevel) (w : Circle) :
    basedBoundary i q w = (triangleRotatedReference i (basedRotation i q)).map.val.eval w := by
  apply Subtype.ext
  exact (congrArg (triangleProjectiveRotation (basedRotation i q))
    (referenceBoundary_val i w)).trans
      (triangleRotatedReference_apply i (basedRotation i q) w).symm

private theorem basedDisc_normalized (i : Fin 3) (q : TrineLevel) :
    TriangleMarkedNormalized i (triangleRotatedReference i (basedRotation i q)) := by
  let g := basedRotation i q
  refine ⟨triangleRotatedReference_mark i g, ?_⟩
  obtain ⟨a, _, ha⟩ := triangle_basis_unique_collision (triangleRotatedReference i g).map
    (triangleRotatedReference i g).class_eq
  have h₀ : (0 : ℂ) ∈ (triangleRotatedReference i g).map.val.triangleDiagonalPoints i := by
    refine ⟨by simp [openDisc], ?_⟩
    rw [triangleRotatedReference_apply, triangleProjectiveRotation_riemann]
    fin_cases i <;>
      simp [rotatedTrineDisc, JainFirst.rotateTriple, Function.iterate_succ_apply',
        trineDisc, riemannTrineToRound, trineDiagonalProjection]
  have h : a = 0 := by simpa only [ha, mem_singleton_iff, eq_comm] using h₀
  simpa only [h] using ha

theorem normalizedDisc_eqOn_based (i : Fin 3) (q : TrineLevel) :
    EqOn (triangleNormalizedDisc i q).map.val
      (triangleRotatedReference i (basedRotation i q)).map.val closedDisc := by
  apply triangleNormalized_eqOn_of_evaluation_eq i _ _
    (triangleNormalizedDisc_normalized i q) (basedDisc_normalized i q)
  rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]
  have hm : (triangleRotatedReference i (basedRotation i q)).mark 0 =
      (⟨1, by simp [discBoundary]⟩ : discBoundary) :=
    Subtype.ext (triangleRotatedReference_mark i (basedRotation i q))
  rw [hm]
  exact (basedBoundary_one i q).symm.trans (basedBoundary_eval i q 1)

/-- All actual two-marked orbits through a given point have the physical
based boundary as their second evaluation. -/
theorem secondEvaluation_eq_based (i : Fin 3) (q : TrineLevel) (a : TriangleTwoMarkedFibre i q) :
    DiscModuli.eval 1 a.val =
      basedBoundary i q (triangleTwoMarkedFibreEquiv i q a).val := by
  obtain ⟨w, rfl⟩ := triangleTwoMarkedOrbit_surjective i q a
  rw [triangleTwoMarkedFibreEquiv_orbit, triangleTwoMarked_secondEvaluation, basedBoundary_eval]
  apply Subtype.ext
  exact normalizedDisc_eqOn_based i q (sphere_subset_closedBall w.val.property)

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private def topVector : Fin 4 → ℝ := ![0, -1, 0, 1]

private theorem topVector_ne_zero : topVector ≠ 0 := by
  intro h
  have h' := congrFun h (3 : Fin 4)
  norm_num [topVector] at h'

private theorem topPoint_projective :
    projectiveTrineHomeomorph.symm p₃ = Projectivization.mk ℝ topVector topVector_ne_zero := by
  change projectiveTrineDiffeomorph.symm
      (projectiveTrineDiffeomorph (shearDiffeomorph.symm (coordinateLine 3))) = _
  rw [Diffeomorph.symm_apply_apply]
  apply shearDiffeomorph.injective
  change shearDiffeomorph (shearDiffeomorph.symm (coordinateLine 3)) =
    shearDiffeomorph (Projectivization.mk ℝ topVector topVector_ne_zero)
  rw [Diffeomorph.apply_symm_apply]
  simp only [shearDiffeomorph, coe_mapDiffeomorph, map_mk, coordinateLine]
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [one_smul]
  change shear topVector = Pi.single (3 : Fin 4) (1 : ℝ)
  ext j
  fin_cases j <;> norm_num [topVector, shear, Pi.single_apply]

/-- The physical trine frame at the degree-three critical point. -/
theorem topPoint_frame :
    (trineHomeomorphSO3 p₃ : Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, 0, -1; 0, -1, 0; -1, 0, 0] := by
  let R := (trineHomeomorphSO3 p₃ : Matrix (Fin 3) (Fin 3) ℝ)
  have h : quaternionProjectorOfRotation R = rankOneProjector topVector := by
    rw [show R = (trineHomeomorphSO3 p₃ : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
      quaternionProjectorOfRotation_trine, topPoint_projective, projector_mk]
  have hP (i j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i j) h
  have h00 := hP 0 0
  have h01 := hP 0 1
  have h02 := hP 0 2
  have h03 := hP 0 3
  have h11 := hP 1 1
  have h12 := hP 1 2
  have h13 := hP 1 3
  have h22 := hP 2 2
  have h23 := hP 2 3
  have h33 := hP 3 3
  norm_num [quaternionProjectorOfRotation, rankOneProjector_apply, topVector,
    dotProduct, Fin.sum_univ_four] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  change R = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

@[expose] def topBoundary (i : Fin 3) (w : Circle) : TrineLevel := basedBoundary i p₃ w

abbrev topProj (i : Fin 3) (w : Circle) :=
  projector (projectiveTrineHomeomorph.symm (topBoundary i w))

/-- The two coordinates that determine membership in the actual output
unstable cell and its projective transverse coordinate. -/
theorem topBoundary_projector (i : Fin 3) (w : Circle) :
    topProj i w 2 2 = ![(1 - (w : ℂ).re) / 4, (1 - (w : ℂ).re) / 16, (1 - (w : ℂ).re) / 16] i ∧
    topProj i w 3 3 = ![(1 + (w : ℂ).re) / 4,
      (7 + (w : ℂ).re - 4 * Real.sqrt 3 * (w : ℂ).im) / 16,
      (7 + (w : ℂ).re + 4 * Real.sqrt 3 * (w : ℂ).im) / 16] i ∧
    topProj i w 2 3 = ![(w : ℂ).im / 4,
      (Real.sqrt 3 * (1 - (w : ℂ).re) - 2 * (w : ℂ).im) / 16,
      (-Real.sqrt 3 * (1 - (w : ℂ).re) - 2 * (w : ℂ).im) / 16] i := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmat :
      (trineHomeomorphSO3 (topBoundary i w) : Matrix (Fin 3) (Fin 3) ℝ) =
        (trineHomeomorphSO3 p₃ : Matrix (Fin 3) (Fin 3) ℝ) *
        (trineHomeomorphSO3 (axialBoundary i w) : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [topBoundary, basedBoundary_frame]
    rfl
  simp only [topProj, ← quaternionProjectorOfRotation_trine, hmat,
    topPoint_frame, axialBoundary_frame, referenceBoundary_frame]
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;>
    simp [quaternionProjectorOfRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [congrArg (fun t : ℝ ↦ t * (w : ℂ).re) hs,
      congrArg (fun t : ℝ ↦ t * (w : ℂ).im) hs]

end JainFirst.PaperFaithful.Pearl2.TopUnary
