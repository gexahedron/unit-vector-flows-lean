module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
public import JainFirst.Floer.StableMarkedRigidity
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.StableExtraction3Automorphisms

/-!
# The cyclically ordered binary root at the collision

The actual ghost marks, rotated to start at one, form a genuine ordered
three-punctured disc. Its normalizer carries the two external and nodal
slots to the fixed binary domain, retaining the nullary insertion position.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The three physically ordered root flags, including the attaching node. -/
def collisionRootMark (upper : Bool) (j : Fin 3) : discBoundary := rootMark upper j

private def angles (upper : Bool) : Fin 3 → ℝ :=
  if upper then ![0, Real.pi/2, Real.pi] else ![0, Real.pi, 2*Real.pi - Real.pi/2]

/-- A literal ordered binary source after rotating the output mark to one. -/
def collisionRootDomain (upper : Bool) : PolygonDomain 2 where
  angle := angles upper
  angle_nonneg := by
    intro i
    cases upper <;> fin_cases i <;> simp [angles] <;> linarith [Real.pi_pos]
  angle_lt := by
    intro i
    cases upper <;> fin_cases i <;> simp [angles] <;> linarith [Real.pi_pos]
  ordered := by
    intro i j hij
    cases upper <;> fin_cases i <;> fin_cases j <;>
      simp_all [angles, Fin.lt_def] <;> linarith [Real.pi_pos]

private theorem exp_last :
    Complex.exp ((↑(2*Real.pi - Real.pi/2) : ℂ) * Complex.I) = -Complex.I := by
  have hArg : (↑(2*Real.pi - Real.pi/2) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I + (-(Real.pi : ℂ)) / 2 * Complex.I := by
    push_cast
    ring
  rw [hArg, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_neg_pi_div_two_mul_I, one_mul]

theorem collisionRootDomain_puncture (upper : Bool) (j : Fin 3) :
    (collisionRootDomain upper).puncture j = -(collisionRootMark upper j : ℂ) := by
  cases upper
  · fin_cases j
    · change Complex.exp ((↑(0 : ℝ) : ℂ) * Complex.I) = -(-1)
      norm_num
    · change Complex.exp ((Real.pi : ℂ) * Complex.I) = -(triangleFirstMark : ℂ)
      rw [firstMark_value, Complex.exp_pi_mul_I]
    · exact exp_last
  · fin_cases j
    · change Complex.exp ((↑(0 : ℝ) : ℂ) * Complex.I) = -(-1)
      norm_num
    · change Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) = -(-Complex.I)
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, neg_neg]
    · change Complex.exp ((Real.pi : ℂ) * Complex.I) = -(triangleFirstMark : ℂ)
      rw [firstMark_value, Complex.exp_pi_mul_I]

/-- The actual root chart is carried to the fixed, ordered three-punctured
binary source with its nodal slot preserved. -/
def orderedCollisionRootGauge (upper : Bool) : DiscAutomorphism :=
  (StableExtraction.rotationDisc (-1) (by simp)).trans
    (stableNormalizer (by decide : 2 ≤ 2) (collisionRootDomain upper))

theorem orderedCollisionRootGauge_marks (upper : Bool) (j : Fin 3) :
    (orderedCollisionRootGauge upper).toFun (collisionRootMark upper j) = normalizedTriangle.puncture j := by
  unfold orderedCollisionRootGauge
  change (stableNormalizer (by decide : 2 ≤ 2) (collisionRootDomain upper)).toFun
    ((-1 : ℂ) * collisionRootMark upper j) = _
  rw [neg_one_mul, ← collisionRootDomain_puncture, stableNormalizer_puncture,
    eq_normalizedTriangle (stableNormalizedDomain (by decide : 2 ≤ 2) (collisionRootDomain upper)).property]

theorem orderedCollisionRootGauge_preserves_map (upper : Bool) :
    EqOn (MinimumY.minimum.centerDisc.val ∘ (orderedCollisionRootGauge upper).toFun)
      MinimumY.minimum.centerDisc.val closedDisc := fun _ _ ↦ rfl

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
