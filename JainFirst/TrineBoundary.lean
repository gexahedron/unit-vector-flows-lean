module

public import JainFirst.TrineDiscs
public import JainFirst.TrineTopology
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.RepresentationTheory.SU2.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The boundary loop of the trine disc

In the ordered frame, the boundary goes once around the rotations about the
north pole. The spin lift joins different points of the two-point fibre.
-/

public noncomputable section

open Metric Matrix WithLp TauCeti
open scoped unitInterval

namespace JainFirst

/-- The boundary of the round trine disc on the unit circle. -/
def roundTrineBoundary (z : Circle) : TrineLevel :=
  ⟨roundTrineDisc z, trineDisc_boundary z z.norm_coe⟩

/-- In the three sphere factors the boundary is the restriction of the disc. -/
@[simp] theorem roundTrineBoundary_val (z : Circle) :
    (roundTrineBoundary z).val = roundTrineDisc z := (rfl)

/-- The disc's restriction to the unit circle is continuous as a map into the trine. -/
theorem continuous_roundTrineBoundary : Continuous roundTrineBoundary := by
  have h : Continuous (fun z : Circle => trineDiscScale * (z : ℂ)) :=
    continuous_const.mul continuous_subtype_val
  have hc : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.continuous_coe
  have h0 : Continuous (fun _ : Circle =>
      OnePoint.homeomorphSphere (OnePoint.infty : OnePoint ℂ)) := continuous_const
  unfold roundTrineBoundary roundTrineDisc trineDisc
  exact (h0.prodMk
    ((OnePoint.homeomorphSphere.continuous.comp (hc.comp h)).prodMk
      (OnePoint.homeomorphSphere.continuous.comp (hc.comp h.neg)))).subtype_mk _

private theorem normSq_boundaryAffine (z : Circle) :
    Complex.normSq (trineDiscScale * z) = 1 / 3 := by
  rw [Complex.normSq_mul, normSq_trineDiscScale, Circle.normSq_coe, mul_one]

private theorem boundaryFrame_first (z : Circle) :
    ofLp ((roundTrineBoundary z).val.1 : Vec3) = ![0, 0, 1] := by
  simp [roundTrineBoundary, roundTrineDisc, trineDisc, OnePoint.coe_homeomorphSphere]

private theorem boundaryFrame_second (z : Circle) :
    ofLp ((Real.sqrt 3)⁻¹ • (((roundTrineBoundary z).val.1 : Vec3) +
      (2 : ℝ) • ((roundTrineBoundary z).val.2.1 : Vec3))) =
        ![(z : ℂ).re, -(z : ℂ).im, 0] := by
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  have hrsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : (trineDiscScale * z).re = (Real.sqrt 3)⁻¹ * (z : ℂ).re := by
    rw [trineDiscScale, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : (trineDiscScale * z).im = (Real.sqrt 3)⁻¹ * (z : ℂ).im := by
    rw [trineDiscScale, ← Complex.ofReal_inv]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp only [roundTrineBoundary, roundTrineDisc, trineDisc, ofLp_smul, ofLp_add,
    OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_infty, OnePoint.sphereCoords_coe,
    normSq_boundaryAffine, hre, him]
  ext i
  fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hr] <;> (try rw [hrsq]) <;> ring

private theorem boundaryRotation (z : Circle) :
    (trineHomeomorphSO3 (roundTrineBoundary z) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, (z : ℂ).re, (z : ℂ).im;
        0, -(z : ℂ).im, (z : ℂ).re;
        1, 0, 0] := by
  rw [coe_trineHomeomorphSO3_apply, boundaryFrame_first, boundaryFrame_second]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply,
    cross_apply]

private theorem boundaryRotation_sq (z : Circle) :
    trineHomeomorphSO3 (roundTrineBoundary (z ^ 2)) =
      SU2.toSO3 (SU2.torusHom z) * trineHomeomorphSO3 (roundTrineBoundary 1) := by
  apply Subtype.ext
  change _ = (SU2.toSO3 (SU2.torusHom z) : Matrix (Fin 3) (Fin 3) ℝ) *
    (trineHomeomorphSO3 (roundTrineBoundary 1) : Matrix (Fin 3) (Fin 3) ℝ)
  rw [boundaryRotation, SU2.coe_toSO3_torusHom, boundaryRotation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Circle.coe_pow]

/-- The boundary positively parametrized once as a loop. -/
def roundTrineBoundaryLoop : Path (roundTrineBoundary 1) (roundTrineBoundary 1) where
  toFun t := roundTrineBoundary (Circle.exp (2 * Real.pi * (t : ℝ)))
  continuous_toFun := continuous_roundTrineBoundary.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))
  source' := by simp
  target' := by
    have h : Circle.exp (2 * Real.pi) = 1 := Circle.exp_eq_one.mpr ⟨1, by simp⟩
    simp [h]

/-- The boundary loop uses the positive once-around parametrization of the unit circle. -/
@[simp] theorem roundTrineBoundaryLoop_apply (t : I) :
    roundTrineBoundaryLoop t = roundTrineBoundary (Circle.exp (2 * Real.pi * (t : ℝ))) := (rfl)

private def trineLift (g : SU2) : Path g (SU2.torusExp Real.pi * g) where
  toFun t := SU2.torusExp (Real.pi * (t : ℝ)) * g
  continuous_toFun := (SU2.continuous_torusExp.comp
    (continuous_const.mul continuous_subtype_val)).mul continuous_const
  source' := by simp
  target' := by simp

private theorem torusExp_pi_ne_one : SU2.torusExp Real.pi ≠ 1 := by
  intro h
  apply Circle.exp_pi_ne_one
  apply SU2.torusHom_injective
  simpa only [SU2.torusExp_def, map_one] using h

private theorem trineLift_projects (g : SU2)
    (hg : SU2.toSO3 g = trineHomeomorphSO3 (roundTrineBoundary 1)) (t : I) :
    SU2.toSO3 (trineLift g t) = trineHomeomorphSO3 (roundTrineBoundaryLoop t) := by
  change SU2.toSO3 (SU2.torusExp (Real.pi * (t : ℝ)) * g) =
    trineHomeomorphSO3 (roundTrineBoundary (Circle.exp (2 * Real.pi * (t : ℝ))))
  rw [map_mul, hg, SU2.torusExp_def]
  have h : Circle.exp (2 * Real.pi * (t : ℝ)) = Circle.exp (Real.pi * (t : ℝ)) ^ 2 := by
    rw [show 2 * Real.pi * (t : ℝ) = 2 * (Real.pi * (t : ℝ)) by ring,
      two_mul, Circle.exp_add, sq]
  rw [h, boundaryRotation_sq]

/-- The boundary loop of the trine disc represents a nontrivial based homotopy class. -/
theorem roundTrineBoundaryLoop_not_homotopic_refl :
    ¬ roundTrineBoundaryLoop.Homotopic (Path.refl (roundTrineBoundary 1)) := by
  intro h
  let p := roundTrineBoundaryLoop.map trineHomeomorphSO3.continuous
  have hp : p.Homotopic (Path.refl (trineHomeomorphSO3 (roundTrineBoundary 1))) := by
    have ht : (Path.refl (roundTrineBoundary 1)).map trineHomeomorphSO3.continuous =
        Path.refl (trineHomeomorphSO3 (roundTrineBoundary 1)) := by
      ext1
      rfl
    simpa only [p, ← ht] using h.map ⟨trineHomeomorphSO3, trineHomeomorphSO3.continuous⟩
  obtain ⟨g, hg⟩ := SU2.toSO3_surjective (trineHomeomorphSO3 (roundTrineBoundary 1))
  let ex : SU2.toSO3 ⁻¹' {trineHomeomorphSO3 (roundTrineBoundary 1)} := ⟨g, hg⟩
  have htarget : SU2.toSO3 (SU2.torusExp Real.pi * g) =
      trineHomeomorphSO3 (roundTrineBoundary 1) :=
    (congrArg SU2.toSO3 (trineLift g).target).symm.trans
      ((trineLift_projects g hg 1).trans
        (congrArg trineHomeomorphSO3 roundTrineBoundaryLoop.target))
  let ey : SU2.toSO3 ⁻¹' {trineHomeomorphSO3 (roundTrineBoundary 1)} :=
    ⟨SU2.torusExp Real.pi * g, htarget⟩
  have hmap : (trineLift g).map SU2.continuous_toSO3 = p.cast ex.property ey.property := by
    ext1
    funext t
    exact trineLift_projects g hg t
  have hm : SU2.isCoveringMap_toSO3.monodromy (Path.Homotopic.Quotient.mk p) ex = ey := by
    apply SU2.isCoveringMap_toSO3.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk (trineLift g))
    calc
      _ = Path.Homotopic.Quotient.mk ((trineLift g).map SU2.continuous_toSO3) := rfl
      _ = Path.Homotopic.Quotient.mk (p.cast ex.property ey.property) :=
        congrArg Path.Homotopic.Quotient.mk hmap
      _ = _ := rfl
  have heq := Path.Homotopic.Quotient.eq.mpr hp
  rw [heq, Path.Homotopic.Quotient.mk_refl, SU2.isCoveringMap_toSO3.monodromy_refl, id_eq] at hm
  exact torusExp_pi_ne_one (mul_right_cancel
    ((congrArg Subtype.val hm.symm).trans (one_mul g).symm))

end JainFirst
