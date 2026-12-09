module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GaugeAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Unitary normal form of a compatible pair (node `cap-degree`, package C, C2)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11e: the index theory of `∂̄`-operators is set up on a
symplectic vector space `(V, ω_V)` with an `ω_V`-compatible complex structure `I_V`; any such pair is isomorphic to
`(ℂ^m, i, Im⟨·,·⟩)`. Floer's strip index theorem in the form `exists_index_stripEuclidean_of_movingBoundary` is stated on
`EuclideanSpace ℂ (Fin (n+1))` with `σ x y = Im ⟪x, y⟫`; this module supplies the identification.

* `hermForm B x y = B x (I • y) + I · B x y` for a real bilinear form `B` on `Fin m → ℂ` which is alternating,
  invariant under multiplication by `I` and positive on `(x, I x)`: a Hermitian inner product;
* `exists_linearEquiv_euclidean_of_hermitian`: a `ℂ`-linear equivalence onto `EuclideanSpace ℂ (Fin m)` carrying
  `hermForm B` to the Euclidean inner product (Gram–Schmidt for `hermForm B`);
* **`exists_unitaryNormalForm`**: for `ω.Compatible J` on a real space of dimension `2m`, an `ℝ`-linear isomorphism
  `e : V ≃L[ℝ] EuclideanSpace ℂ (Fin m)` with `e (J v) = I • e v` and `Im ⟪e v, e w⟫ = ω v w`.
-/

public noncomputable section

open Complex Module TauCeti
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

/-- The coordinate space `Fin m → ℂ` as a carrier for a second inner product. -/
@[expose] def HermCoord (m : ℕ) : Type := Fin m → ℂ

instance (m : ℕ) : AddCommGroup (HermCoord m) := inferInstanceAs (AddCommGroup (Fin m → ℂ))

instance (m : ℕ) : Module ℂ (HermCoord m) := inferInstanceAs (Module ℂ (Fin m → ℂ))

section Hermitian

variable {m : ℕ} (B : LinearMap.BilinForm ℝ (Fin m → ℂ))

/-- The Hermitian form `B x (I y) + I · B x y`. -/
@[expose] def hermForm (x y : Fin m → ℂ) : ℂ := ⟨B x (I • y), B x y⟩

variable {B}

theorem hermForm_re (x y : Fin m → ℂ) : (hermForm B x y).re = B x (I • y) := rfl

theorem hermForm_im (x y : Fin m → ℂ) : (hermForm B x y).im = B x y := rfl

theorem hermForm_add_left (x y z : Fin m → ℂ) :
    hermForm B (x + y) z = hermForm B x z + hermForm B y z := by
  apply Complex.ext
  · simp only [hermForm_re, add_re, map_add, LinearMap.add_apply]
  · simp only [hermForm_im, add_im, map_add, LinearMap.add_apply]

theorem smul_eq_re_add_im (r : ℂ) (x : Fin m → ℂ) : r • x = r.re • x + r.im • (I • x) := by
  funext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im r]
  ring

variable (hanti : ∀ x y, B x y = -B y x) (hinv : ∀ x y, B (I • x) (I • y) = B x y)
  (hpos : ∀ x, x ≠ 0 → 0 < B x (I • x))

include hinv in
theorem apply_I_smul_left (x y : Fin m → ℂ) : B (I • x) y = -B x (I • y) := by
  have h := hinv (I • x) y
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h
  linarith

include hanti hinv in
theorem hermForm_conj_symm (x y : Fin m → ℂ) : conj (hermForm B y x) = hermForm B x y := by
  apply Complex.ext
  · rw [conj_re, hermForm_re, hermForm_re, hanti y (I • x), apply_I_smul_left hinv, neg_neg]
  · rw [conj_im, hermForm_im, hermForm_im, hanti y x, neg_neg]

include hinv in
theorem hermForm_I_smul_left (x y : Fin m → ℂ) : hermForm B (I • x) y = conj I * hermForm B x y := by
  apply Complex.ext
  · simp only [hermForm_re, hermForm_im, conj_I, mul_re, neg_re, I_re, neg_im, I_im]
    rw [hinv]
    ring
  · simp only [hermForm_re, hermForm_im, conj_I, mul_im, neg_re, I_re, neg_im, I_im]
    rw [apply_I_smul_left hinv]
    ring

include hinv in
theorem hermForm_smul_left (r : ℂ) (x y : Fin m → ℂ) :
    hermForm B (r • x) y = conj r * hermForm B x y := by
  have hreal (a : ℝ) (z : Fin m → ℂ) : hermForm B (a • z) y = (a : ℂ) * hermForm B z y := by
    apply Complex.ext <;> simp [hermForm_re, hermForm_im, map_smul, LinearMap.smul_apply]
  have hadd (z w : Fin m → ℂ) : hermForm B (z + w) y = hermForm B z y + hermForm B w y := by
    apply Complex.ext <;> simp [hermForm_re, hermForm_im, map_add, LinearMap.add_apply]
  rw [smul_eq_re_add_im r x, hadd, hreal, hreal, hermForm_I_smul_left hinv]
  conv_rhs => rw [← Complex.re_add_im r]
  simp only [map_add, conj_ofReal, map_mul, conj_I]
  ring

include hpos in
theorem hermForm_self_re_nonneg (x : Fin m → ℂ) : 0 ≤ (hermForm B x x).re := by
  rw [hermForm_re]
  by_cases hx : x = 0
  · simp [hx]
  · exact (hpos x hx).le

include hpos in
theorem eq_zero_of_hermForm_self (x : Fin m → ℂ) (h : hermForm B x x = 0) : x = 0 := by
  by_contra hx
  have h' := congrArg Complex.re h
  rw [hermForm_re, zero_re] at h'
  exact (hpos x hx).ne' h'

include hanti hinv hpos in
/-- **Gram–Schmidt for `hermForm B`**: a `ℂ`-linear equivalence onto `EuclideanSpace ℂ (Fin m)` carrying the Hermitian
form to the Euclidean inner product. -/
theorem exists_linearEquiv_euclidean_of_hermitian :
    ∃ e : (Fin m → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m),
      ∀ x y, ⟪e x, e y⟫_ℂ = hermForm B x y := by
  let cd : InnerProductSpace.Core ℂ (HermCoord m) :=
    { inner := fun x y ↦ hermForm B x y
      conj_inner_symm := fun x y ↦ hermForm_conj_symm hanti hinv x y
      re_inner_nonneg := fun x ↦ hermForm_self_re_nonneg hpos x
      add_left := fun x y z ↦ hermForm_add_left x y z
      smul_left := fun x y r ↦ hermForm_smul_left hinv r x y
      definite := fun x h ↦ eq_zero_of_hermForm_self hpos x h }
  let _ : NormedAddCommGroup (HermCoord m) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ (HermCoord m) := InnerProductSpace.ofCore cd.toCore
  have _ : FiniteDimensional ℂ (HermCoord m) := inferInstanceAs (FiniteDimensional ℂ (Fin m → ℂ))
  have hdim : finrank ℂ (HermCoord m) = m := by
    change finrank ℂ (Fin m → ℂ) = m
    simp
  let b := (stdOrthonormalBasis ℂ (HermCoord m)).reindex (finCongr hdim)
  let i : (Fin m → ℂ) ≃ₗ[ℂ] HermCoord m := LinearEquiv.refl ℂ (Fin m → ℂ)
  refine ⟨i.trans b.repr.toLinearEquiv, fun x y ↦ ?_⟩
  change ⟪b.repr (i x), b.repr (i y)⟫_ℂ = hermForm B x y
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

end Hermitian

section Normal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Unitary normal form** (Seidel §11e): a compatible pair `(ω, J)` on a real space of dimension `2m` is isomorphic to
`(EuclideanSpace ℂ (Fin m), I, Im ⟪·,·⟫)`. -/
theorem exists_unitaryNormalForm {Ω : SymplecticForm V} {J : AlmostComplexStructure V} (hJ : Ω.Compatible J)
    {m : ℕ} (hdim : finrank ℝ V = 2 * m) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℂ (Fin m),
      (∀ v, e (J v) = I • e v) ∧ ∀ v w, (⟪e v, e w⟫_ℂ).im = Ω v w := by
  let Jc : V →L[ℝ] V := J.toLinearMap.toContinuousLinearMap
  have hJc : Jc * Jc = -1 := by
    ext v
    simp [Jc]
  obtain ⟨A, hA⟩ := Excision.exists_complexEquiv Jc hJc hdim
  have hAJ (v : V) : A (J v) = I • A v := hA v
  have hAsymm (x : Fin m → ℂ) : A.symm (I • x) = J (A.symm x) := by
    apply A.injective
    rw [A.apply_symm_apply, hAJ, A.apply_symm_apply]
  let B : LinearMap.BilinForm ℝ (Fin m → ℂ) :=
    (Ω.toBilinForm.compl₁₂ (A.symm : (Fin m → ℂ) →ₗ[ℝ] V) (A.symm : (Fin m → ℂ) →ₗ[ℝ] V))
  have hB (x y : Fin m → ℂ) : B x y = Ω (A.symm x) (A.symm y) := rfl
  have hanti : ∀ x y, B x y = -B y x := fun x y ↦ by
    rw [hB, hB]
    exact (Ω.isAlt.neg_eq _ _).symm
  have hinv : ∀ x y, B (I • x) (I • y) = B x y := fun x y ↦ by
    rw [hB, hB, hAsymm, hAsymm]
    exact (Ω.invariant_iff J).mp hJ.invariant _ _
  have hpos : ∀ x, x ≠ 0 → 0 < B x (I • x) := fun x hx ↦ by
    rw [hB, hAsymm]
    have hx' : A.symm x ≠ 0 := fun h ↦ hx (by simpa using congrArg A h)
    exact ((Ω.tames_iff_associated_pos J).mpr hJ.positive) _ hx'
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_euclidean_of_hermitian hanti hinv hpos
  let eL : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin m) := A.toLinearEquiv.trans (e₀.restrictScalars ℝ)
  refine ⟨eL.toContinuousLinearEquiv, fun v ↦ ?_, fun v w ↦ ?_⟩
  · change e₀ (A (J v)) = I • e₀ (A v)
    rw [hAJ, map_smul]
  · change (⟪e₀ (A v), e₀ (A w)⟫_ℂ).im = Ω v w
    rw [he₀, hermForm_im, hB, A.symm_apply_apply, A.symm_apply_apply]

end Normal

end JainFirst.Unconditional.Polygon.Caps.Degree
