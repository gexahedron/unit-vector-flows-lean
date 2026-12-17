module

public import JainFirst.Native.StripAnalysis.StripUnitaryEndNormalization

/-!
# Extension of entire unitary end-face paths

The endpoint coordinate changes of a compactified strip need not be constant
in its transverse coordinate. Two arbitrary continuous unitary end-face paths
extend over the square. The construction contracts each transverse path to
its midpoint and connects the two midpoint matrices by the checked smooth
unitary plateau. No frame classification is assumed.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup
open scoped ContDiff Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Square" => I × I

/-- Continuity of a unitary family can be checked on its actual real-linear
Euclidean action. The matrix entries are read on the fixed standard basis. -/
theorem continuous_stripUnitary_of_action {X : Type*} [TopologicalSpace X] {n : ℕ}
    (W : X → U n) (e : X → H n ≃L[ℝ] H n)
    (he : Continuous fun x ↦ (e x : H n →L[ℝ] H n))
    (hW : ∀ x v, UnitaryGroup.toLinearIsometryEquiv (W x) v = e x v) :
    Continuous W := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hEval : Continuous fun x ↦ e x (EuclideanSpace.single j 1) :=
    he.clm_apply continuous_const
  have hEntry : Continuous fun x ↦ (e x (EuclideanSpace.single j 1)) i :=
    (EuclideanSpace.proj i).continuous.comp hEval
  refine hEntry.congr fun x ↦ ?_
  have h := congrArg (fun y : H n ↦ y i) (hW x (EuclideanSpace.single j 1))
  rw [UnitaryGroup.toLinearIsometryEquiv_single] at h
  exact h.symm

/-- The two full unitary end-face paths extend over the compactified strip,
not merely at two selected endpoint points. -/
theorem exists_stripUnitary_endPath_extension {n : ℕ} (L R : C(I, U n)) :
    ∃ G : C(Square, U n), (∀ t, G (0, t) = L t) ∧ (∀ t, G (1, t) = R t) := by
  let m : I := ⟨1 / 2, by norm_num⟩
  let a (q : Square) : I := ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) / 2, by
    have hs0 := q.1.property.1
    have hs1 := q.1.property.2
    have ht0 := q.2.property.1
    have ht1 := q.2.property.2
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)]⟩
  let b (q : Square) : I := ⟨(q.1 : ℝ) * (q.2 : ℝ) + (1 - (q.1 : ℝ)) / 2, by
    have hs0 := q.1.property.1
    have hs1 := q.1.property.2
    have ht0 := q.2.property.1
    have ht1 := q.2.property.2
    constructor
    · positivity
    · nlinarith [mul_nonneg hs0 (sub_nonneg.mpr ht1)]⟩
  have ha : Continuous a := continuous_induced_rng.2 (by dsimp [a]; fun_prop)
  have hb : Continuous b := continuous_induced_rng.2 (by dsimp [b]; fun_prop)
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripUnitary_plateau (L m) (R m)
  have hCc : Continuous C := continuous_induced_rng.2 hC.continuous
  let G (q : Square) := L (a q) * (L m)⁻¹ * C (4 * (q.1 : ℝ) - 2) * (R m)⁻¹ * R (b q)
  have hG : Continuous G := by
    exact ((((L.continuous.comp ha).mul continuous_const).mul
      (hCc.comp (by fun_prop))).mul continuous_const).mul (R.continuous.comp hb)
  have haL (t : I) : a (0, t) = t := Subtype.ext (by simp [a])
  have hbL (t : I) : b (0, t) = m := Subtype.ext (by simp [b, m])
  have haR (t : I) : a (1, t) = m := Subtype.ext (by simp [a, m])
  have hbR (t : I) : b (1, t) = t := Subtype.ext (by simp [b])
  have hC0 : C (-2) = L m := hCL _ (by norm_num)
  have hC1 : C (4 - 2) = R m := hCR _ (by norm_num)
  refine ⟨⟨G, hG⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · change G (0, t) = L t
    simp [G, haL, hbL, hC0, mul_assoc]
  · change G (1, t) = R t
    simp [G, haR, hbR, hC1, mul_assoc]

end JainFirst.Native.StripAnalysis
