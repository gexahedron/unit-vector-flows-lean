/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Focused backport from TauCeti commit 0be4294580a29a23dc04f8d6dc5c80ba83a11ea5:
LinearAlgebra/Projectivization/Signs.lean and
Geometry/Manifold/Morse/Projectivization.lean.
The namespace is local to this delivery; the pinned dependency is unchanged.
-/
module

public import JainFirst.Floer.V5.Cards.Morse3Projective
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Algebra.SMul
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-!
# Actual coordinate reflections on real projective Morse models

These are diffeomorphisms of the existing real projective manifold. Their fixed
points in the reflected coordinate's affine open consist of that coordinate
point alone. No trajectory count or transversality assertion is an input.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

/-- CE03/LI02, adaptation. Coordinate sign changes commute with the real scalars,
so the actual linear action descends to the actual projective manifold. -/
instance instSMulCommClassProjectiveSigns {ι K : Type*} [Ring K] :
    SMulCommClass (ι → ℤˣ) K (ι → K) :=
  SMulCommClass.symm _ _ _

/-- LI02, adaptation. Sign changes preserve each actual affine projective open. -/
@[simp] theorem projectiveSigns_mem_affineOpen_iff {n : ℕ}
    (ε : Fin (n + 1) → ℤˣ) (k : Fin (n + 1))
    (x : ℙ ℝ (Fin (n + 1) → ℝ)) : ε • x ∈ affineOpen k ↔ x ∈ affineOpen k := by
  induction x using ind with | h v hv =>
  rw [smul_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff, Pi.smul_apply',
    smul_ne_zero_iff_ne]

/-- LI02, adaptation. Every sign change fixes each coordinate line. -/
theorem projectiveSigns_coordinateLine {n : ℕ} (ε : Fin (n + 1) → ℤˣ)
    (k : Fin (n + 1)) :
    ε • Floer.V5.Morse3.coordinateLine k = Floer.V5.Morse3.coordinateLine k := by
  change ε • mk ℝ (Pi.single k 1) (by simp) = mk ℝ (Pi.single k 1) (by simp)
  rw [smul_mk, mk_eq_mk_iff']
  refine ⟨((ε k : ℤ) : ℝ), funext fun i ↦ ?_⟩
  rcases eq_or_ne i k with rfl | hi <;> simp [Units.smul_def, *]

/-- LI02, adaptation. In the affine open at the reflected coordinate, a fixed point
of the actual reflection must be that coordinate line. The remaining fixed locus
lies in the closed complementary projective hyperplane. -/
theorem projectiveReflection_fixed_in_affineOpen {n : ℕ} {b : Fin (n + 1)}
    {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (h : (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • x = x)
    (hx : x ∈ affineOpen b) : x = Floer.V5.Morse3.coordinateLine b := by
  induction x using ind with | h v hv =>
  rw [mk_mem_affineOpen_iff] at hx
  rw [smul_mk, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have hb := congrFun ha b
  simp only [Pi.smul_apply', Pi.mulSingle_eq_same, Units.smul_def, Units.val_neg,
    Units.val_one, neg_smul, one_smul, Pi.smul_apply, smul_eq_mul] at hb
  have ha1 : a = -1 := mul_right_cancel₀ hx (by rw [hb, neg_one_mul])
  have hv' : v = v b • Pi.single b 1 := funext fun i ↦ by
    rcases eq_or_ne i b with rfl | hi
    · simp
    have hi' := congrFun ha i
    simp only [Pi.smul_apply', Pi.mulSingle_eq_of_ne hi, one_smul, Pi.smul_apply,
      smul_eq_mul, ha1, neg_one_mul] at hi'
    have h2 : (2 : ℝ) * v i = 0 := by linarith
    simp [hi, (mul_eq_zero.1 h2).resolve_left (by norm_num : (2 : ℝ) ≠ 0)]
  change mk ℝ v hv = mk ℝ (Pi.single b 1) (by simp)
  rw [mk_eq_mk_iff']
  exact ⟨v b, hv'.symm⟩

/-- LI02, adaptation. The actual quadratic projective Morse function is invariant
under every coordinate sign change, before counting trajectories. -/
theorem projectiveMomentFunction_signs {n : ℕ} (w : Fin (n + 1) → ℝ)
    (ε : Fin (n + 1) → ℤˣ) (x : ℙ ℝ (Fin (n + 1) → ℝ)) :
    projectiveMomentFunction ℝ w (ε • x) = projectiveMomentFunction ℝ w x := by
  induction x using ind with | h v hv =>
  simp only [smul_mk, projectiveMomentFunction_mk, Pi.smul_apply', norm_units_zsmul]

/-- LI02, adaptation. The signs induced in an actual affine chart. -/
@[expose] def chartSigns {n : ℕ} (ε : Fin (n + 1) → ℤˣ) (k : Fin (n + 1)) : Fin n → ℤˣ :=
  fun j ↦ ε (k.succAbove j) * ε k

/-- LI02, adaptation. Coordinate formula for the affine chart signs. -/
@[simp] theorem chartSigns_apply {n : ℕ} (ε : Fin (n + 1) → ℤˣ)
    (k : Fin (n + 1)) (j : Fin n) :
    chartSigns ε k j = ε (k.succAbove j) * ε k := rfl

/-- LI02, adaptation. Actual projective sign changes act linearly in the affine
chart, as needed to preserve the Euclidean Morse-chart metric. -/
theorem affineChart_signs_smul {n : ℕ} (ε : Fin (n + 1) → ℤˣ) (k : Fin (n + 1))
    (x : ℙ ℝ (Fin (n + 1) → ℝ)) :
    affineChart k (ε • x) = chartSigns ε k • affineChart k x := by
  induction x using ind with | h v hv =>
  ext j
  have hk : ((ε k : ℤ) : ℝ) * (ε k : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  simp only [smul_mk, affineChart_mk, Pi.smul_apply', chartSigns_apply, Units.smul_def,
    zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  rw [mul_div_mul_comm, div_eq_mul_inv ((ε (k.succAbove j) : ℤ) : ℝ),
    inv_eq_of_mul_eq_one_right hk]

/-- CE03/LI02, construction-existence. The actual smooth reflection negating the
`b`-th homogeneous coordinate of real projective space. -/
@[expose] def projectiveReflection {n : ℕ} (b : Fin (n + 1)) :
    ℙ ℝ (Fin (n + 1) → ℝ) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
      ℙ ℝ (Fin (n + 1) → ℝ) :=
  Diffeomorph.constSmul 𝓘(ℝ, Fin n → ℝ) ∞ (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ)

/-- LI02, adaptation. The smooth reflection evaluates as the actual homogeneous
coordinate sign action, without unfolding the dependency's opaque constructor. -/
@[simp] theorem projectiveReflection_apply {n : ℕ} (b : Fin (n + 1))
    (x : ℙ ℝ (Fin (n + 1) → ℝ)) :
    projectiveReflection b x = (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • x := by
  unfold projectiveReflection
  exact Diffeomorph.constSmul_apply _ _

/-- LI02, adaptation. Applying the coordinate reflection twice is identity. -/
theorem projectiveReflection_involutive {n : ℕ} (b : Fin (n + 1)) :
    Involutive (projectiveReflection b) := by
  have he : (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) * Pi.mulSingle b (-1) = 1 := by
    ext i
    by_cases hi : i = b <;> simp [hi]
  intro x
  rw [projectiveReflection_apply, projectiveReflection_apply]
  rw [← mul_smul, he, one_smul]

/-- LI02, adaptation. All coordinate critical points are fixed by this reflection. -/
@[simp] theorem projectiveReflection_coordinateLine {n : ℕ} (a b : Fin (n + 1)) :
    projectiveReflection b (Floer.V5.Morse3.coordinateLine a) =
      Floer.V5.Morse3.coordinateLine a := by
  rw [projectiveReflection_apply]
  exact projectiveSigns_coordinateLine _ _

/-- LI02, adaptation. Distinct coordinate indices determine distinct actual
projective critical points. -/
theorem projective_coordinateLine_ne {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b) :
    Floer.V5.Morse3.coordinateLine a ≠ Floer.V5.Morse3.coordinateLine b := by
  intro heq
  have hv := congrArg
    (projectiveMomentFunction ℝ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))) heq
  simp only [Floer.V5.Morse3.coordinateLine, projectiveMomentFunction_mk_single] at hv
  apply hab
  apply Fin.ext
  exact_mod_cast hv

/-- LI02, adaptation. Reflection preserves the actual Morse function. -/
@[simp] theorem projectiveMomentFunction_reflection {n : ℕ} (w : Fin (n + 1) → ℝ)
    (b : Fin (n + 1)) (x : ℙ ℝ (Fin (n + 1) → ℝ)) :
    projectiveMomentFunction ℝ w (projectiveReflection b x) =
      projectiveMomentFunction ℝ w x := by
  rw [projectiveReflection_apply]
  exact projectiveMomentFunction_signs w _ x

end JainFirst.PaperFaithful.Pearl2
