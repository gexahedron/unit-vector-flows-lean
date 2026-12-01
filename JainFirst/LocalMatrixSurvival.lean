module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.Abel

/-!
# Idempotent survival by one matrix inverse

If a closed, homotopy-idempotent matrix becomes a boundary over the residue
field, lifting gives `e - z = D a` with z zero over the residue field and
`D z = 0`. The matrix `1 - z` is a unit. The identity
`e * (1 - z) = D (e * a - h)` gives a primitive for e after multiplying
by the closed inverse. No regular parameter, Noetherian hypothesis, Krull
intersection, cohomology ring construction, or finiteness of cohomology is used.
-/

@[expose] public section
namespace LocalMatrixSurvival

section Differential

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (D : A →ₗ[R] A)
variable (hprod : ∀ a b, D (a * b) = D a * b + a * D b)

include hprod

private theorem d_one : D 1 = 0 := by
  have h := hprod 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by simpa using h.symm)

private theorem range_mul_closed {x y : A} (hx : x ∈ LinearMap.range D)
    (hy : D y = 0) : x * y ∈ LinearMap.range D := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z * y, by rw [hprod, hy, mul_zero, add_zero]⟩

private theorem closed_mul_range {x y : A} (hx : D x = 0)
    (hy : y ∈ LinearMap.range D) : x * y ∈ LinearMap.range D := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨x * z, by rw [hprod, hx, zero_mul, zero_add]⟩

/-- The inverse of a closed unit is closed for a derivation. -/
theorem closed_unit_inverse (u : Aˣ) (hu : D (u : A) = 0) :
    D ((u⁻¹ : Aˣ) : A) = 0 := by
  have hz : (u : A) * D ((u⁻¹ : Aˣ) : A) = 0 := by
    calc
      (u : A) * D ((u⁻¹ : Aˣ) : A) = D ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
        rw [hprod, hu, zero_mul, zero_add]
      _ = 0 := by simpa using d_one D hprod
  have h := congrArg (fun z : A => ((u⁻¹ : Aˣ) : A) * z) hz
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h

/-- General boundary lemma. It assumes only a unit in the underlying matrix
algebra, and applies to an idempotent on cohomology (no strict idempotent lift). -/
theorem projection_boundary_of_unit_complement
    {e z : A}
    (ce : D e = 0) (cz : D z = 0)
    (he : e * e - e ∈ LinearMap.range D)
    (hf : e - z ∈ LinearMap.range D)
    (hunit : IsUnit (1 - z)) : e ∈ LinearMap.range D := by
  have hboundary : e * (1 - z) ∈ LinearMap.range D := by
    have h := (LinearMap.range D).sub_mem (closed_mul_range D hprod ce hf) he
    convert h using 1
    simp only [mul_sub, mul_one]
    abel
  obtain ⟨u, hu⟩ := hunit
  have cu : D (u : A) = 0 := by
    rw [hu, map_sub, d_one D hprod, cz, sub_zero]
  have cinv := closed_unit_inverse D hprod u cu
  have h := range_mul_closed D hprod hboundary cinv
  rw [← hu] at h
  simpa only [mul_assoc, Units.mul_inv, mul_one] using h

end Differential

section Matrices

variable {R n : Type*} [CommRing R] [IsLocalRing R]
variable [Fintype n] [DecidableEq n]

omit [IsLocalRing R] in
/-- The determinant test also works for a concrete presentation of the residue field. -/
theorem isUnit_one_sub_of_map_zero {k : Type*} [Field k] (ρ : R →+* k)
    (units : ∀ a : R, ρ a ≠ 0 → IsUnit a) {z : Matrix n n R}
    (hz : z.map ρ = 0) : IsUnit (1 - z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply units
  rw [ρ.map_det]
  have h : (1 - z).map ρ = 1 := by
    ext i j
    have hij := congrFun (congrFun hz i) j
    simpa [Matrix.sub_apply, Matrix.one_apply] using hij
  change ((1 - z).map ρ).det ≠ 0
  rw [h, Matrix.det_one]
  exact one_ne_zero

/-- Identity minus any matrix that vanishes over the residue field is
invertible. This is just the determinant criterion over a local ring. -/
theorem isUnit_one_sub_of_residue_zero {z : Matrix n n R}
    (hz : z.map (IsLocalRing.residue R) = 0) : IsUnit (1 - z) :=
  isUnit_one_sub_of_map_zero (IsLocalRing.residue R)
    (fun a ha => (IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha) hz

/-- A closed homotopy idempotent that is a boundary after reduction to the
residue field is already a boundary. A lifted primitive h supplies `hres`.
No regularity of a parameter, Noetherianity, or finiteness of cohomology is used. -/
theorem projection_boundary_of_residue_boundary
    (D : Matrix n n R →ₗ[R] Matrix n n R)
    (hprod : ∀ a b, D (a * b) = D a * b + a * D b)
    (hsq : ∀ a, D (D a) = 0)
    {e h : Matrix n n R} (ce : D e = 0)
    (he : e * e - e ∈ LinearMap.range D)
    (hres : (e - D h).map (IsLocalRing.residue R) = 0) :
    e ∈ LinearMap.range D := by
  apply projection_boundary_of_unit_complement D hprod ce
    (show D (e - D h) = 0 by rw [map_sub, ce, hsq, sub_self]) he
  · exact ⟨h, by abel⟩
  · exact isUnit_one_sub_of_residue_zero hres

/-- The nonzero homotopy idempotent survives passage to the residue field.
Only the natural compatibility of the actual differentials with coefficient
reduction is needed; no cohomology base-change assertion is used. -/
theorem projection_survives_residue
    (D : Matrix n n R →ₗ[R] Matrix n n R)
    (D₀ : Matrix n n (IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
      Matrix n n (IsLocalRing.ResidueField R))
    (hprod : ∀ a b, D (a * b) = D a * b + a * D b)
    (hsq : ∀ a, D (D a) = 0)
    (hmap : ∀ a, (D a).map (IsLocalRing.residue R) =
      D₀ (a.map (IsLocalRing.residue R)))
    {e : Matrix n n R} (ce : D e = 0)
    (he : e * e - e ∈ LinearMap.range D)
    (hne : e ∉ LinearMap.range D) :
    e.map (IsLocalRing.residue R) ∉ LinearMap.range D₀ := by
  classical
  rintro ⟨h₀, hh₀⟩
  let h : Matrix n n R := fun i j =>
    (IsLocalRing.residue_surjective (h₀ i j)).choose
  have hh : h.map (IsLocalRing.residue R) = h₀ := by
    ext i j
    exact (IsLocalRing.residue_surjective (h₀ i j)).choose_spec
  have h_eq : (D h).map (IsLocalRing.residue R) = e.map (IsLocalRing.residue R) := by
    rw [hmap, hh, hh₀]
  apply hne
  apply projection_boundary_of_residue_boundary D hprod hsq ce he
  ext i j
  have hij := congrFun (congrFun h_eq i) j
  simpa only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply,
    sub_eq_zero] using hij.symm

end Matrices
end LocalMatrixSurvival
