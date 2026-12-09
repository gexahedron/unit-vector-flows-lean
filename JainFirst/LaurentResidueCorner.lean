module

public import JainFirst.LaurentCornerDescent
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective

/-! # Total Hom at the residue field -/

@[expose] public noncomputable section
namespace JainFirst.LaurentCorners
open Matrix
open scoped Classical

variable {k : Type} [Field k] [CharP k 2] {m n : ℕ}

omit [CharP k 2] in
private theorem generalizedInverse (a : Mat m m k) : ∃ h, a*h*a = a := by
  let d := a.toLin'
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨l, hl⟩ := s.exists_extend
  refine ⟨l.toMatrix', Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply]
  have h₁ := LinearMap.congr_fun hl (d.rangeRestrict x)
  have h₂ := congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))
  change l (d x) = s (d.rangeRestrict x) at h₁
  change d (s (d.rangeRestrict x)) = d x at h₂
  exact (congrArg d h₁).trans h₂

omit [CharP k 2] in
private theorem residueProjection (a : Mat m m k) (ha : a*a=0) :
    ∃ p, a*p=0 ∧ p*a=0 ∧ Homologous a a 1 p := by
  obtain ⟨h, hh⟩ := generalizedInverse a
  refine ⟨1 - differential a a h, ?_, ?_, h, ?_⟩
  · simp [differential, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc a a, ha,
      ← Matrix.mul_assoc a h, hh]
  · simp [differential, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc h a a, ha, hh]
  · change differential a a h = 1 - (1 - differential a a h)
    abel

private theorem projected_ne_zero {a e p : Mat m m k} (cp : Closed a a p)
    (hp : Homologous a a 1 p) (ce : Closed a a e) (hne : ¬ Boundary a a e) : p*e*p ≠ 0 := by
  intro h
  have hh : Homologous a a e e := by simp [Homologous]
  have c1 : Closed a a 1 := by
    simp only [Closed, differential, Matrix.one_mul, Matrix.mul_one]
    ext i j; exact CharTwo.add_self_eq_zero (a i j)
  have h' := homologous_mul (homologous_mul hp hh cp ce) hp (closed_mul cp ce) c1
  apply hne
  change e ∈ LinearMap.range (dLinear a a)
  simpa only [Homologous, Matrix.one_mul, Matrix.mul_one, h, sub_zero] using h'

omit [CharP k 2] in
private theorem rankOne_between {v : Mat n n k} {u : Mat m m k} (hv : v ≠ 0) (hu : u ≠ 0) :
    ∃ x : Mat n m k, v*x*u ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, v i j ≠ 0 := by
    by_contra! h; exact hv (Matrix.ext h)
  obtain ⟨s,t,hst⟩ : ∃ s t, u s t ≠ 0 := by
    by_contra! h; exact hu (Matrix.ext h)
  refine ⟨Matrix.single j s 1, fun h => mul_ne_zero hij hst ?_⟩
  have hz := congrFun (congrFun h i) t
  simpa [Matrix.mul_apply, Matrix.single, ite_and] using hz

/-- A rank-one matrix detects the mixed corner. No parity restriction is placed
on that matrix, so this also detects a morphism between different parities. -/
theorem residueCorner {a e : Mat m m k} {b f : Mat n n k} (ha : a*a=0) (hb : b*b=0)
    (ce : Closed a a e) (cf : Closed b b f) (ne : ¬ Boundary a a e) (nf : ¬ Boundary b b f) :
    ¬ VanishingCorner (a := a) (b := b) e f := by
  obtain ⟨p, ap, pa, hp⟩ := residueProjection a ha
  obtain ⟨q, bq, qb, hq⟩ := residueProjection b hb
  have cp : Closed a a p := by simp [Closed, differential, ap, pa]
  have cq : Closed b b q := by simp [Closed, differential, bq, qb]
  obtain ⟨x, hx⟩ := rankOne_between (projected_ne_zero cq hq cf nf) (projected_ne_zero cp hp ce ne)
  have cc : Closed b a (q*x*p) := by
    simp [Closed, differential, ← Matrix.mul_assoc b q, Matrix.mul_assoc, bq, pa]
  intro hv
  obtain ⟨v, h⟩ := hv _ cc
  apply hx
  calc
    (q*f*q)*x*(p*e*p) = q*(f*(q*x*p)*e)*p := by simp only [Matrix.mul_assoc]
    _ = q*(differential b a v)*p := by rw [h]
    _ = 0 := by simp [differential, Matrix.mul_add,
      ← Matrix.mul_assoc q b, Matrix.mul_assoc, qb, ap]

end JainFirst.LaurentCorners
