module

public import JainFirst.Pairwise.TrineSpatialCappedPhaseClass
import all JainFirst.SquareBoundaryWinding
import all JainFirst.SquareRelativeClass
import all JainFirst.DiscBoundaryWinding
import all TauCeti.Topology.Category.TopPair

/-!
# The true positive orientation of the compact interior rectangle

The affine physical square has unit relative winding. The check uses
the four actual normalized edges, each with its own genuine angle lift,
and retains the existing lower-minus-upper singular-chain convention.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Metric Set TauCeti Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Pairwise.TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "sq" => (unitInterval × unitInterval)

def axisCoord (t : unitInterval) : ℝ := 2*(t:ℝ)-1
theorem continuous_axisCoord : Continuous axisCoord := by
  unfold axisCoord
  fun_prop
@[simp] private theorem axisCoord_zero : axisCoord 0 = -1 := by norm_num [axisCoord]
@[simp] private theorem axisCoord_one : axisCoord 1 = 1 := by norm_num [axisCoord]

/-- Ordered real axes, rather than a reflected or reversed rectangle. -/
def centeredInteriorSquare : C(sq,ℂ) :=
  ⟨fun t ↦ (axisCoord t.1 : ℂ) + (axisCoord t.2 : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp (continuous_axisCoord.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (continuous_axisCoord.comp continuous_snd)).mul continuous_const)⟩

/-- Its full boundary avoids the origin in the true positive coordinate. -/
def centeredInteriorSquarePair : squareBoundaryPair ⟶ complexPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom centeredInteriorSquare) (by
    rintro ⟨s,t⟩ h
    change s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 at h
    intro he
    change centeredInteriorSquare (s,t) = 0 at he
    rcases h with h|h|h|h
    · subst s
      have h := congrArg Complex.re he
      simp [centeredInteriorSquare,Complex.mul_re] at h
    · subst s
      have h := congrArg Complex.re he
      simp [centeredInteriorSquare,Complex.mul_re] at h
    · subst t
      have h := congrArg Complex.im he
      simp [centeredInteriorSquare] at h
    · subst t
      have h := congrArg Complex.im he
      simp [centeredInteriorSquare] at h)

private def rightHalf (y : ℝ) : ℂ := 1 + (y : ℂ) * Complex.I

private theorem rightHalf_pos (y : ℝ) : 0 < (rightHalf y).re := by
  simp [rightHalf,Complex.mul_re]

private theorem continuous_arg_rightHalf : Continuous (Complex.arg ∘ rightHalf) :=
  Complex.continuousOn_arg.comp_continuous (by unfold rightHalf; fun_prop)
    (fun y ↦ Complex.mem_slitPlane_iff.2 (Or.inl (rightHalf_pos y)))

private theorem inner_rightHalf_arg (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (rightHalf s).arg = s * (Real.pi / 4) := by
  have hNorm : ‖rightHalf s‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    rcases hs with rfl|rfl <;> norm_num [rightHalf,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  rw [Complex.arg_of_re_nonneg (rightHalf_pos s).le,hNorm]
  have hIm : (rightHalf s).im = s := by simp [rightHalf,Complex.mul_im]
  rw [hIm]
  have hSin : 1 / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four,div_eq_div_iff (Real.sqrt_ne_zero'.2 (by norm_num)) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 from by norm_num)]
  rcases hs with rfl|rfl
  · rw [hSin,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),one_mul]
  · rw [neg_div,hSin,Real.arcsin_neg,Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]),neg_one_mul]

private theorem phase_rightHalf_rotation (u : Circle) (y : ℝ)
    (z : ({(0:ℂ)}ᶜ : Set ℂ)) (hz : (z : ℂ) = (u:ℂ)*rightHalf y) :
    Circle.exp (Complex.arg u + (rightHalf y).arg) = puncturedComplexDirection z := by
  apply Subtype.ext
  unfold puncturedComplexDirection
  change ↑(Circle.exp (Complex.arg u + (rightHalf y).arg)) =
    ((complSingletonHomotopyEquivSphere (0:ℂ)) z : ℂ)
  rw [coe_complSingletonHomotopyEquivSphere_apply,sub_zero,hz,norm_mul,Circle.norm_coe,one_mul,
    Circle.exp_add,Circle.exp_arg,Circle.coe_mul,Circle.coe_exp,Complex.real_smul]
  have hNZ : ‖rightHalf y‖ ≠ 0 := norm_ne_zero_iff.mpr (fun hh ↦ by
    have h := rightHalf_pos y
    rw [hh,Complex.zero_re] at h
    exact (lt_irrefl 0) h)
  let w := rightHalf y
  have hExp := Complex.norm_mul_exp_arg_mul_I w
  have hN : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hNZ
  have he (k : ℂ) : (‖w‖:ℂ)⁻¹ * ((‖w‖:ℂ)*k) = k := inv_mul_cancel_left₀ hN _
  change (u:ℂ) * cexp ((w.arg:ℂ)*Complex.I) = (↑(‖w‖⁻¹):ℂ) * ((u:ℂ)*w)
  rw [Complex.ofReal_inv]
  calc
    _ = (u:ℂ) * ((‖w‖:ℂ)⁻¹ * ((‖w‖:ℂ) * cexp ((w.arg:ℂ)*Complex.I))) :=
      congrArg ((u:ℂ)*·) (he _).symm
    _ = _ := by rw [hExp]; ring

/-- Each sign is verified separately, so the induced absolute sphere
cannot pick up an unnoticed minus sign in the surgery. -/
theorem centeredInteriorSquare_relative_winding :
    complexRelativeWinding
      (TopPair.singularHomologyMap centeredInteriorSquarePair Zₘ 2 orientedSquareRelativeClass) = 1 := by
  let F := scalarSquareBoundaryPhase centeredInteriorSquarePair
  let α (s : unitInterval) := (rightHalf (axisCoord s)).arg
  let β (s : unitInterval) := (rightHalf (-axisCoord s)).arg
  let rotBottom : Circle := ⟨-Complex.I,mem_sphere_zero_iff_norm.2 (by simp)⟩
  let rotTop : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.2 (by simp)⟩
  let rotLeft : Circle := -1
  have hα : Continuous α := continuous_arg_rightHalf.comp continuous_axisCoord
  have hβ : Continuous β := continuous_arg_rightHalf.comp continuous_axisCoord.neg
  have hB : ∀ s, Circle.exp (Complex.arg rotBottom + α s) =
      F (squareBoundaryHorizontal 0 (Or.inl rfl) s) := by
    intro s
    apply phase_rightHalf_rotation
    change centeredInteriorSquare (s,0) = (-Complex.I) * rightHalf (axisCoord s)
    apply Complex.ext <;> simp [centeredInteriorSquare,rightHalf,Complex.mul_re,Complex.mul_im]
  have hT : ∀ s, Circle.exp (Complex.arg rotTop + β s) =
      F (squareBoundaryHorizontal 1 (Or.inr rfl) s) := by
    intro s
    apply phase_rightHalf_rotation
    change centeredInteriorSquare (s,1) = Complex.I * rightHalf (-axisCoord s)
    apply Complex.ext <;> simp [centeredInteriorSquare,rightHalf,Complex.mul_re,Complex.mul_im]
  have hR : ∀ s, Circle.exp (0 + α s) =
      F (squareBoundaryVertical 1 (Or.inr rfl) s) := by
    intro s
    simpa only [F,α,scalarSquareBoundaryPhase,ContinuousMap.comp_apply,Circle.coe_one,Complex.arg_one] using
      (phase_rightHalf_rotation (1:Circle) (axisCoord s)
        ((TopPair.Hom.snd centeredInteriorSquarePair)
          (squareBoundaryVertical 1 (Or.inr rfl) s))
        (by change centeredInteriorSquare (1,s) = (1:ℂ)*rightHalf (axisCoord s)
            simp [centeredInteriorSquare,rightHalf]))
  have hL : ∀ s, Circle.exp (Complex.arg rotLeft + β s) =
      F (squareBoundaryVertical 0 (Or.inl rfl) s) := by
    intro s
    apply phase_rightHalf_rotation
    change centeredInteriorSquare (0,s) = (-1:ℂ) * rightHalf (-axisCoord s)
    apply Complex.ext <;> simp [centeredInteriorSquare,rightHalf,Complex.mul_re,Complex.mul_im]
  have hα₀ : α 0 = -(Real.pi / 4) := by
    simp only [α,axisCoord_zero,inner_rightHalf_arg _ (Or.inr rfl),neg_one_mul]
  have hα₁ : α 1 = Real.pi / 4 := by
    simp only [α,axisCoord_one,inner_rightHalf_arg _ (Or.inl rfl),one_mul]
  have hβ₀ : β 0 = Real.pi / 4 := by
    simp only [β,axisCoord_zero,neg_neg,inner_rightHalf_arg _ (Or.inl rfl),one_mul]
  have hβ₁ : β 1 = -(Real.pi / 4) := by
    simp only [β,axisCoord_one,inner_rightHalf_arg _ (Or.inr rfl),neg_one_mul]
  have hWind := complexRelativeWinding_square_angles centeredInteriorSquarePair
  change _ = circlePathAngle (F.comp (squareBoundaryHorizontal 0 (Or.inl rfl))) -
    circlePathAngle (F.comp (squareBoundaryHorizontal 1 (Or.inr rfl))) +
    (circlePathAngle (F.comp (squareBoundaryVertical 1 (Or.inr rfl))) -
      circlePathAngle (F.comp (squareBoundaryVertical 0 (Or.inl rfl)))) at hWind
  rw [circlePathAngle_eq_of_lift _ _ (continuous_const.add hα) hB,
    circlePathAngle_eq_of_lift _ _ (continuous_const.add hβ) hT,
    circlePathAngle_eq_of_lift _ _ (continuous_const.add hα) hR,
    circlePathAngle_eq_of_lift _ _ (continuous_const.add hβ) hL] at hWind
  simp only [Pi.add_apply,hα₀,hα₁,hβ₀,hβ₁] at hWind
  let w : ℤ := complexRelativeWinding
    (TopPair.singularHomologyMap centeredInteriorSquarePair Zₘ 2 orientedSquareRelativeClass)
  change w = 1
  change (w:ℝ) * (2*Real.pi) = _ at hWind
  have he : (w:ℝ) = 1 := by nlinarith [Real.pi_pos]
  exact_mod_cast he

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.centeredInteriorSquare_relative_winding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.centeredInteriorSquare_relative_winding
