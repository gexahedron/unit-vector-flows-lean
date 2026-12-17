module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.RealImage
public import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The Maslov loop of two strip boundary frames

Two upper boundary frames with the same end values determine a closed loop of
unitary matrices by taking their pointwise quotient. Its real image is an actual
loop of maximal totally real planes. The change of a determinant angle computes
its integer Maslov index. This construction needs only continuous frames on a
finite interval; it does not require capping operators or absolute endpoint
gradings.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

/-- A closed unitary frame gives the loop of its real spans. -/
def unitaryFrameMaslovLoop {n : ℕ} (A : I → U n) (hA : Continuous A)
    (h01 : A 0 = A 1) : TotallyRealLoop (EuclideanSpace ℂ (Fin n)) :=
  TotallyRealLoop.ofRealImage (fun t ↦ Unitary.toUnits (A t))
    (Unitary.continuous_toUnits.comp hA) (by rw [h01])

@[simp]
theorem unitaryFrameMaslovLoop_apply {n : ℕ} (A : I → U n) (hA : Continuous A)
    (h01 : A 0 = A 1) (t : I) :
    unitaryFrameMaslovLoop A hA h01 t = (A t : Mat n).realImage := by
  rw [unitaryFrameMaslovLoop, TotallyRealLoop.ofRealImage_apply, Unitary.val_toUnits_apply]

/-- The actual circle-valued determinant of a closed unitary frame. -/
@[expose]
def unitaryFrameDeterminantLoop {n : ℕ} (A : I → U n) (hA : Continuous A)
    (h01 : A 0 = A 1) : Path (detCircle (A 0)) (detCircle (A 0)) where
  toFun t := detCircle (A t)
  continuous_toFun := continuous_detCircle.comp hA
  source' := rfl
  target' := congrArg detCircle h01.symm

@[simp]
theorem unitaryFrameDeterminantLoop_apply {n : ℕ} (A : I → U n) (hA : Continuous A)
    (h01 : A 0 = A 1) (t : I) :
    unitaryFrameDeterminantLoop A hA h01 t = detCircle (A t) := rfl

/-- The full Maslov index of a unitary-framed plane loop is twice the winding of
its actual determinant loop, independently of any choice of angle lift. -/
theorem maslovIndex_unitaryFrameMaslovLoop {n : ℕ}
    (A : I → U n) (hA : Continuous A) (h01 : A 0 = A 1) :
    (unitaryFrameMaslovLoop A hA h01).maslovIndex =
      2 * Circle.degree (unitaryFrameDeterminantLoop A hA h01) := by
  let d := unitaryFrameDeterminantLoop A hA h01
  have h := (unitaryFrameMaslovLoop A hA h01).maslovIndex_eq_degree
    (isMaximalTotallyReal_realSubspace (n := Fin n)) (d.mul d) fun t ↦ by
      rw [maslovPhase_eq_det_sq (A t) _ (unitaryFrameMaslovLoop_apply A hA h01 t)]
      simp only [d, Path.mul_apply, Circle.coe_mul, unitaryFrameDeterminantLoop_apply,
        coe_detCircle, pow_two]
  rw [h, Circle.degree_mul]
  ring

/-- A continuous determinant angle counts half-turns in the real-span Maslov loop. -/
theorem maslovIndex_unitaryFrameMaslovLoop_of_phase {n : ℕ}
    (A : I → U n) (hA : Continuous A) (h01 : A 0 = A 1)
    (θ : I → ℝ) (hθ : Continuous θ)
    (hPhase : ∀ t, Circle.exp (θ t) = detCircle (A t))
    (k : ℤ) (hChange : θ 1 - θ 0 = k * Real.pi) :
    (unitaryFrameMaslovLoop A hA h01).maslovIndex = k := by
  refine (unitaryFrameMaslovLoop A hA h01).maslovIndex_eq_of_sub_eq
    (L₀ := realSubspace (Fin n)) (isMaximalTotallyReal_realSubspace (n := Fin n))
    (θ := fun t ↦ 2 * θ t) (continuous_const.mul hθ) ?_ ?_
  · intro t
    rw [maslovPhase_eq_det_sq (A t) _ (unitaryFrameMaslovLoop_apply A hA h01 t),
      ← coe_detCircle, ← hPhase t, Circle.coe_exp, pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · nlinarith [hChange]

/-- The affine parametrization with endpoints `-R` and `R`. -/
def stripFrameTime (R : ℝ) (t : I) : ℝ := (2 * (t : ℝ) - 1) * R

@[simp]
theorem stripFrameTime_zero (R : ℝ) : stripFrameTime R 0 = -R := by
  simp [stripFrameTime]

@[simp]
theorem stripFrameTime_one (R : ℝ) : stripFrameTime R 1 = R := by
  norm_num [stripFrameTime]

theorem continuous_stripFrameTime (R : ℝ) : Continuous (stripFrameTime R) := by
  unfold stripFrameTime
  fun_prop

/-- The relative frame uses the reversed orientation of the upper edge of the first strip. -/
def stripRelativeFrame {n : ℕ} (A B : ℝ → U n) (R : ℝ) (t : I) : U n :=
  B (stripFrameTime R t) * (A (stripFrameTime R t))⁻¹

theorem continuous_stripRelativeFrame {n : ℕ} (A B : ℝ → U n)
    (hA : Continuous A) (hB : Continuous B) (R : ℝ) :
    Continuous (stripRelativeFrame A B R) :=
  (hB.comp (continuous_stripFrameTime R)).mul
    ((hA.comp (continuous_stripFrameTime R)).inv)

theorem stripRelativeFrame_zero {n : ℕ} (A B : ℝ → U n) (R : ℝ)
    (hLeft : A (-R) = B (-R)) : stripRelativeFrame A B R 0 = 1 := by
  simp [stripRelativeFrame, hLeft]

theorem stripRelativeFrame_one {n : ℕ} (A B : ℝ → U n) (R : ℝ)
    (hRight : A R = B R) : stripRelativeFrame A B R 1 = 1 := by
  simp [stripRelativeFrame, hRight]

/-- The concrete loop of relative upper frames for two strips with the same end frames. -/
def stripRelativeFrameMaslovLoop {n : ℕ} (A B : ℝ → U n)
    (hA : Continuous A) (hB : Continuous B) (R : ℝ)
    (hLeft : A (-R) = B (-R)) (hRight : A R = B R) :
    TotallyRealLoop (EuclideanSpace ℂ (Fin n)) :=
  unitaryFrameMaslovLoop (stripRelativeFrame A B R)
    (continuous_stripRelativeFrame A B hA hB R)
    ((stripRelativeFrame_zero A B R hLeft).trans
      (stripRelativeFrame_one A B R hRight).symm)

@[simp]
theorem stripRelativeFrameMaslovLoop_apply {n : ℕ} (A B : ℝ → U n)
    (hA : Continuous A) (hB : Continuous B) (R : ℝ)
    (hLeft : A (-R) = B (-R)) (hRight : A R = B R) (t : I) :
    stripRelativeFrameMaslovLoop A B hA hB R hLeft hRight t =
      (stripRelativeFrame A B R t : Mat n).realImage := by
  rw [stripRelativeFrameMaslovLoop, unitaryFrameMaslovLoop_apply]

/-- The difference of the negatively signed determinant angles is the ordinary angle of
the relative frame. -/
theorem stripRelativeFrame_det_phase {n : ℕ} (A B : ℝ → U n)
    (θA θB : ℝ → ℝ)
    (hPhaseA : ∀ s, Circle.exp (-θA s) = detCircle (A s))
    (hPhaseB : ∀ s, Circle.exp (-θB s) = detCircle (B s)) (R : ℝ) (t : I) :
    Circle.exp (θA (stripFrameTime R t) - θB (stripFrameTime R t)) =
      detCircle (stripRelativeFrame A B R t) := by
  rw [stripRelativeFrame, map_mul, map_inv, ← hPhaseA, ← hPhaseB,
    Circle.exp_neg, Circle.exp_neg, inv_inv, Circle.exp_sub]
  exact div_eq_mul_inv _ _ |>.trans (mul_comm _ _)

/-- The exact integer Maslov difference is computed by the change of the difference of
determinant angles; no reduction modulo two occurs. -/
theorem maslovIndex_stripRelativeFrameMaslovLoop_of_phase {n : ℕ}
    (A B : ℝ → U n) (hA : Continuous A) (hB : Continuous B) (R : ℝ)
    (hLeft : A (-R) = B (-R)) (hRight : A R = B R)
    (θA θB : ℝ → ℝ) (hθA : Continuous θA) (hθB : Continuous θB)
    (hPhaseA : ∀ s, Circle.exp (-θA s) = detCircle (A s))
    (hPhaseB : ∀ s, Circle.exp (-θB s) = detCircle (B s))
    (k : ℤ)
    (hChange : (θA R - θB R) - (θA (-R) - θB (-R)) = k * Real.pi) :
    (stripRelativeFrameMaslovLoop A B hA hB R hLeft hRight).maslovIndex = k := by
  apply maslovIndex_unitaryFrameMaslovLoop_of_phase
    (θ := fun t ↦ θA (stripFrameTime R t) - θB (stripFrameTime R t))
  · exact (hθA.comp (continuous_stripFrameTime R)).sub
      (hθB.comp (continuous_stripFrameTime R))
  · exact stripRelativeFrame_det_phase A B θA θB hPhaseA hPhaseB R
  · simpa only [stripFrameTime_zero, stripFrameTime_one] using hChange

end JainFirst.Native.StripAnalysis
