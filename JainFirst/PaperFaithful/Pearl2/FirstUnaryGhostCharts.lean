module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionRootDomain
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionRootDomain
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.StableExtraction3Automorphisms

/-!
# Normalizing the ghost component of any unary mark collision

Rotate the output to one, lift the two remaining boundary points to
strictly positive ordered angles, and use the native polygon normalizer.
The order determines the nullary slot in the actual binary source.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private def circularAngle (w : Circle) : ℝ :=
  if (w : ℂ).arg < 0 then (w : ℂ).arg + 2 * Real.pi else (w : ℂ).arg

private theorem circularAngle_exp (w : Circle) : Circle.exp (circularAngle w) = w := by
  unfold circularAngle
  split
  · rw [Circle.exp_add_two_pi, Circle.exp_arg]
  · exact Circle.exp_arg w

private theorem circularAngle_bounds {w : Circle} (hw : w ≠ 1) :
    circularAngle w ∈ Ioo 0 (2 * Real.pi) := by
  unfold circularAngle
  have ha := Complex.neg_pi_lt_arg (w : ℂ)
  have hb := Complex.arg_le_pi (w : ℂ)
  have hz : (w : ℂ).arg ≠ 0 := fun h ↦ hw (Circle.arg_eq_zero.mp h)
  split
  · constructor <;> linarith [Real.pi_pos]
  · rename_i h
    exact ⟨(le_of_not_gt h).lt_of_ne' hz, hb.trans_lt (by linarith [Real.pi_pos])⟩

private def rotateValue (out x : discBoundary) : Circle :=
  (out : Circle)⁻¹ * (x : Circle)

private theorem rotateValue_injective (out : discBoundary) : Injective (rotateValue out) := by
  intro a b h
  change (out : Circle)⁻¹ * (a : Circle) = (out : Circle)⁻¹ * (b : Circle) at h
  exact mul_left_cancel h

private theorem rotateValue_output (out : discBoundary) : rotateValue out out = 1 := by
  simp [rotateValue]

private def rotateOutput (out : discBoundary) : DiscAutomorphism :=
  StableExtraction.rotationDisc ((↑((out : Circle)⁻¹) : ℂ)) (Circle.norm_coe ((out : Circle)⁻¹))

private theorem rotateOutput_apply (out x : discBoundary) :
    (rotateOutput out).toFun x = (rotateValue out x : ℂ) := rfl

private def rootAngles (a b : ℝ) : Fin 3 → ℝ := ![0, a, b]

private def rootDomain (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 2 * Real.pi) :
    PolygonDomain 2 where
  angle := rootAngles a b
  angle_nonneg := by
    intro j
    fin_cases j <;> simp [rootAngles] <;> linarith
  angle_lt := by
    intro j
    fin_cases j <;> simp [rootAngles] <;> linarith [Real.pi_pos]
  ordered := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all [rootAngles, Fin.lt_def]
    exact ha.trans hab

private def threeFlags (out a b : discBoundary) : Fin 3 → discBoundary := ![out, a, b]

private theorem normalize_ordered (out a b : discBoundary)
    (ha : a ≠ out) (hb : b ≠ out)
    (hab : circularAngle (rotateValue out a) < circularAngle (rotateValue out b)) :
    ∃ f : DiscAutomorphism, ∀ j, f.toFun (threeFlags out a b j) = normalizedTriangle.puncture j := by
  have hA := circularAngle_bounds (w := rotateValue out a) (by
    intro h
    apply ha
    exact rotateValue_injective out (h.trans (rotateValue_output out).symm))
  have hB := circularAngle_bounds (w := rotateValue out b) (by
    intro h
    apply hb
    exact rotateValue_injective out (h.trans (rotateValue_output out).symm))
  let d := rootDomain (circularAngle (rotateValue out a)) (circularAngle (rotateValue out b))
    hA.1 hab hB.2
  refine ⟨(rotateOutput out).trans (stableNormalizer (by decide : 2 ≤ 2) d), fun j ↦ ?_⟩
  have hrot : (rotateOutput out).toFun (threeFlags out a b j) = d.puncture j := by
    rw [rotateOutput_apply]
    fin_cases j
    · change (rotateValue out out : ℂ) = Complex.exp ((↑(0 : ℝ) : ℂ) * Complex.I)
      rw [rotateValue_output]
      simp
    · change (rotateValue out a : ℂ) = (Circle.exp (circularAngle (rotateValue out a)) : ℂ)
      rw [circularAngle_exp]
    · change (rotateValue out b : ℂ) = (Circle.exp (circularAngle (rotateValue out b)) : ℂ)
      rw [circularAngle_exp]
  change (stableNormalizer (by decide : 2 ≤ 2) d).toFun
    ((rotateOutput out).toFun (threeFlags out a b j)) = _
  rw [hrot, stableNormalizer_puncture,
    eq_normalizedTriangle (stableNormalizedDomain (by decide : 2 ≤ 2) d).property]

private theorem transport_to_collision (upper : Bool) (out a b : discBoundary)
    (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (threeFlags out a b j) = normalizedTriangle.puncture j) :
    ∀ j, (f.trans (orderedCollisionRootGauge upper).symm).toFun (threeFlags out a b j) =
      (collisionRootMark upper j : ℂ) := by
  intro j
  let g := orderedCollisionRootGauge upper
  change g.invFun (f.toFun (threeFlags out a b j)) = _
  rw [hf, ← orderedCollisionRootGauge_marks upper j]
  exact g.inverse.1 (sphere_subset_closedBall (collisionRootMark upper j).property)

/-- Three distinct actual boundary flags admit the requisite
ordered normal form, with the chosen order encoded by the nullary slot. -/
theorem ghostFlags_to_collision (out inp node : discBoundary)
    (hoi : out ≠ inp) (hon : out ≠ node) (hin : inp ≠ node) :
    ∃ (upper : Bool) (f : DiscAutomorphism),
      f.toFun out = (collisionRootMark upper 0 : ℂ) ∧
      f.toFun inp = (collisionRootMark upper (nodeSlot upper).rev.succ : ℂ) ∧
      f.toFun node = (collisionRootMark upper (nodeSlot upper).succ : ℂ) := by
  have hne : circularAngle (rotateValue out inp) ≠ circularAngle (rotateValue out node) := by
    intro h
    apply hin
    apply rotateValue_injective out
    simpa only [circularAngle_exp] using congrArg Circle.exp h
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨f, hf⟩ := normalize_ordered out inp node hoi.symm hon.symm h
    let g := f.trans (orderedCollisionRootGauge true).symm
    have hh := transport_to_collision true out inp node f hf
    exact ⟨true, g, hh 0, hh 1, hh 2⟩
  · obtain ⟨f, hf⟩ := normalize_ordered out node inp hon.symm hoi.symm h
    let g := f.trans (orderedCollisionRootGauge false).symm
    have hh := transport_to_collision false out node inp f hf
    exact ⟨false, g, hh 0, hh 2, hh 1⟩

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
