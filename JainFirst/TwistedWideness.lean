module

public import JainFirst.LaurentPearl

/-!
# Twisted wideness from a Leibniz rule and multiplicative generation

This is the algebraic content of Biran–Cornea's wide criterion (BC07 Prop. 6.1.4, twisted as
in BC12 Prop. 3.3.1), in the form used for the local Floer calculations.

* Abstractly, a linear map satisfying the Leibniz rule for a bilinear product vanishes as soon
  as it vanishes on a set generating the module under the product. A two-sided unit is killed
  automatically. In characteristic two, for a commuting product, the square of any element is
  killed, and the cube is sent to `δ a · a²`.
* On Laurent counts with vanishing Morse part, the first possibly nonzero order of the unary
  operation is such a derivation of the constant product (`leadingDifferential_leibniz`). By
  induction on the order, the unary operation vanishes once every order vanishes on a
  generating set, granted the lower orders vanish.
* If the generators lie in degrees zero and one, degrees are nonnegative and the Maslov period
  `N` is at least two, only the order-one term on the degree-one generators (the `D₁` term) has
  to be checked.

The trine collapse `trineLaurentUnary_eq_zero` is recovered from the general statement. The
antidiagonal sphere is not generated in degrees at most one; it is recovered from the general
statement with all generators, by parity.
-/

public noncomputable section

open scoped BigOperators LaurentPolynomial

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.FloerCountData

section Abstract

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A set generates the module under a bilinear product if every submodule containing it and
closed under the product is everything. -/
@[expose]
def GeneratesUnderProduct (μ : M →ₗ[R] M →ₗ[R] M) (S : Set M) : Prop :=
  ∀ p : Submodule R M, S ⊆ p → (∀ a ∈ p, ∀ b ∈ p, μ a b ∈ p) → p = ⊤

/-- Abstract wideness: a Leibniz map that vanishes on generators vanishes. -/
theorem leibniz_eq_zero_of_generates (μ : M →ₗ[R] M →ₗ[R] M) (δ : M →ₗ[R] M)
    (hL : ∀ a b, δ (μ a b) = μ (δ a) b + μ a (δ b)) {S : Set M}
    (hgen : GeneratesUnderProduct μ S) (hS : ∀ s ∈ S, δ s = 0) : δ = 0 := by
  have h := hgen (LinearMap.ker δ) hS fun a ha b hb ↦ by
    rw [LinearMap.mem_ker] at ha hb ⊢
    rw [hL, ha, hb, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  ext a
  have ha : a ∈ LinearMap.ker δ := h ▸ Submodule.mem_top
  simpa using ha

/-- A Leibniz map kills a two-sided unit, in every characteristic. -/
theorem leibniz_unit_eq_zero (μ : M →ₗ[R] M →ₗ[R] M) (δ : M →ₗ[R] M)
    (hL : ∀ a b, δ (μ a b) = μ (δ a) b + μ a (δ b)) {e : M}
    (hl : ∀ a, μ e a = a) (hr : ∀ a, μ a e = a) : δ e = 0 := by
  have h := hL e e
  rw [hl, hr, hl] at h
  simpa using h

/-- In characteristic two, a Leibniz map kills squares when the product commutes with the
image of the derivation. -/
theorem leibniz_square_eq_zero [CharP R 2] (μ : M →ₗ[R] M →ₗ[R] M) (δ : M →ₗ[R] M)
    (hL : ∀ a b, δ (μ a b) = μ (δ a) b + μ a (δ b)) (a : M)
    (hcomm : μ (δ a) a = μ a (δ a)) : δ (μ a a) = 0 := by
  rw [hL, hcomm, ← two_smul R, CharTwo.two_eq_zero, zero_smul]

/-- In characteristic two the derivative of a cube is the derivative of the factor times the
square. -/
theorem leibniz_cube_eq [CharP R 2] (μ : M →ₗ[R] M →ₗ[R] M) (δ : M →ₗ[R] M)
    (hL : ∀ a b, δ (μ a b) = μ (δ a) b + μ a (δ b)) (a : M)
    (hcomm : μ (δ a) a = μ a (δ a)) : δ (μ a (μ a a)) = μ (δ a) (μ a a) := by
  rw [hL, leibniz_square_eq_zero μ δ hL a hcomm, map_zero, add_zero]

/-- A set containing a basis generates. -/
theorem generatesUnderProduct_of_basis {ι : Type*} (μ : M →ₗ[R] M →ₗ[R] M)
    (b : Module.Basis ι R M) {S : Set M} (hS : ∀ i, b i ∈ Submodule.span R S ∨
      ∃ x ∈ Submodule.span R S, ∃ y ∈ Submodule.span R S, ∃ r : R, b i = r • μ x y) :
    GeneratesUnderProduct μ S := by
  intro p hSp hμ
  have hspan : Submodule.span R S ≤ p := Submodule.span_le.mpr hSp
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rcases hS i with h | ⟨x, hx, y, hy, r, h⟩
  · exact hspan h
  · rw [h]
    exact p.smul_mem r (hμ x (hspan hx) y (hspan hy))

end Abstract

section Laurent

variable {K I : Type*} [Field K] [Fintype I] (c : SingleObject K[T;T⁻¹] I)

/-- The constant-order binary counts as a bilinear product on coefficient vectors. -/
def leadingProduct : (I → K) →ₗ[K] (I → K) →ₗ[K] (I → K) :=
  LinearMap.mk₂ K (fun a b z ↦ ∑ i, ∑ j, a i * b j * (c.singleCoeff ![i, j] z).coeff 0)
    (fun a a' b ↦ by
      funext z
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun s a b ↦ by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun a b b' ↦ by
      funext z
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun s a b ↦ by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

/-- The order-`r` unary counts as a linear map on coefficient vectors. -/
def leadingDifferentialAt (r : ℤ) : (I → K) →ₗ[K] (I → K) :=
  Matrix.vecMulLinear fun i z ↦ (c.singleCoeff ![i] z).coeff r

variable [DecidableEq I]

theorem leadingProduct_single (i j : I) :
    c.leadingProduct (Pi.single i 1) (Pi.single j 1) =
      fun z ↦ (c.singleCoeff ![i, j] z).coeff 0 := by
  funext z
  simp [leadingProduct, Pi.single_apply]

omit [DecidableEq I] in
theorem leadingDifferentialAt_apply (r : ℤ) (a : I → K) (z : I) :
    c.leadingDifferentialAt r a z = ∑ i, a i * (c.singleCoeff ![i] z).coeff r := by
  simp [leadingDifferentialAt, Matrix.vecMul, dotProduct]

theorem leadingDifferentialAt_single (r : ℤ) (i : I) :
    c.leadingDifferentialAt r (Pi.single i 1) = fun z ↦ (c.singleCoeff ![i] z).coeff r := by
  funext z
  simp [leadingDifferentialAt_apply, Pi.single_apply]

/-- The basis identity of `leadingDifferential_leibniz` is the Leibniz rule for the linear
extensions. -/
theorem leadingDifferentialAt_leibniz [CharP K 2] (degree : I → ZMod 2)
    (hdegree : c.RespectsParity (fun _ _ ↦ degree)) (hboundary : c.BoundaryIdentity)
    (hcurv : ∀ z, c.singleCoeff ![] z = 0) (r : ℤ)
    (hD : ∀ i z s, s < r → (c.singleCoeff ![i] z).coeff s = 0)
    (hP : ∀ i j z s, s < 0 → (c.singleCoeff ![i, j] z).coeff s = 0) (a b : I → K) :
    c.leadingDifferentialAt r (c.leadingProduct a b) =
      c.leadingProduct (c.leadingDifferentialAt r a) b +
        c.leadingProduct a (c.leadingDifferentialAt r b) := by
  have h := LinearMap.ext_basis (B := (c.leadingProduct).compr₂ (c.leadingDifferentialAt r))
    (B' := c.leadingProduct ∘ₗ c.leadingDifferentialAt r +
      (c.leadingProduct).compl₂ (c.leadingDifferentialAt r))
    (Pi.basisFun K I) (Pi.basisFun K I) fun i j ↦ by
      simp only [Pi.basisFun_apply, LinearMap.compr₂_apply, LinearMap.add_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.compl₂_apply]
      funext z
      have hL := c.leadingDifferential_leibniz degree hdegree hboundary hcurv r hD hP i j z
      rw [leadingProduct_single, leadingDifferentialAt_single, leadingDifferentialAt_single,
        leadingDifferentialAt_apply, Pi.add_apply]
      simp only [leadingProduct, LinearMap.mk₂_apply, Pi.single_apply, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hL]
      congr 1
      rw [Finset.sum_comm]
      simp
  exact congrArg (fun B ↦ B a b) h

/-- General collapse. Suppose the Laurent counts on finitely many generators have the stated
index, satisfy the boundary identity, have no curvature and no Morse part. Suppose that `S`
generates the coefficient vectors under the constant product, and that at every positive order
`r`, once all lower orders vanish, the order-`r` unary operation vanishes on `S`. Then the whole
unary operation vanishes. -/
theorem laurentUnary_eq_zero_of_generates [CharP K 2] (degree : I → ℤ) (N : ℤ)
    (hN : (N : ZMod 2) = 0) (hindex : c.LaurentIndex degree N)
    (hboundary : c.BoundaryIdentity) (hcurv : ∀ z, c.singleCoeff ![] z = 0)
    (hMorse : ∀ i z, (c.singleCoeff ![i] z).coeff 0 = 0)
    (S : Set (I → K)) (hgen : GeneratesUnderProduct c.leadingProduct S)
    (hstep : ∀ r : ℕ, 0 < r → (∀ s : ℕ, s < r → ∀ i z, (c.singleCoeff ![i] z).coeff s = 0) →
      ∀ v ∈ S, c.leadingDifferentialAt r v = 0) :
    ∀ i z, c.singleCoeff ![i] z = 0 := by
  have hneg (i z : I) (r : ℤ) (hr : r < 0) : (c.singleCoeff ![i] z).coeff r = 0 :=
    not_not.mp fun hn ↦ (not_le_of_gt hr) (hindex 1 ![i] z r hn).1
  have hdegree := hindex.respectsParity hN
  have hD (r : ℕ) : ∀ i z, (c.singleCoeff ![i] z).coeff r = 0 := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r = 0
      · subst r
        exact hMorse
      have hlow (i z : I) (s : ℤ) (hs : s < (r : ℤ)) : (c.singleCoeff ![i] z).coeff s = 0 := by
        by_cases hs' : s < 0
        · exact hneg i z s hs'
        · lift s to ℕ using (by omega)
          exact ih s (by omega) i z
      have hzero : c.leadingDifferentialAt r = 0 :=
        leibniz_eq_zero_of_generates c.leadingProduct (c.leadingDifferentialAt r)
          (c.leadingDifferentialAt_leibniz _ hdegree hboundary hcurv r hlow
            (fun i j z s hs ↦ not_not.mp fun hn ↦ (not_le_of_gt hs) (hindex 2 _ z s hn).1))
          hgen (hstep r (Nat.pos_of_ne_zero hr) ih)
      intro i z
      have h := congrFun (c.leadingDifferentialAt_single r i) z
      rw [hzero] at h
      exact h.symm
  intro i z
  ext r
  by_cases hr : r < 0
  · exact hneg i z r hr
  · lift r to ℕ using (by omega)
    exact hD r i z

/-- Twisted wideness for generators in degrees at most one (BC07 Prop. 6.1.4 / BC12
Prop. 3.3.1, cohomological form). With nonnegative degrees and an even Maslov period `N ≥ 2`,
the unary operation vanishes as soon as the order-one counts on the generators vanish. For
`N > 2`, or for generators of degree zero, the hypothesis `hFirst` holds for degree reasons. -/
theorem laurentUnary_eq_zero_of_lowDegree_generators [CharP K 2] (degree : I → ℤ) (N : ℤ)
    (hN2 : 2 ≤ N) (hN : (N : ZMod 2) = 0) (hnonneg : ∀ i, 0 ≤ degree i)
    (hindex : c.LaurentIndex degree N)
    (hboundary : c.BoundaryIdentity) (hcurv : ∀ z, c.singleCoeff ![] z = 0)
    (hMorse : ∀ i z, (c.singleCoeff ![i] z).coeff 0 = 0)
    (S : Set I) (hSdeg : ∀ s ∈ S, degree s ≤ 1)
    (hgen : GeneratesUnderProduct c.leadingProduct ((fun s ↦ Pi.single s 1) '' S))
    (hFirst : ∀ s ∈ S, ∀ z, (c.singleCoeff ![s] z).coeff 1 = 0) :
    ∀ i z, c.singleCoeff ![i] z = 0 := by
  refine c.laurentUnary_eq_zero_of_generates degree N hN hindex hboundary hcurv hMorse _ hgen ?_
  rintro r hr - _ ⟨s, hs, rfl⟩
  rw [leadingDifferentialAt_single]
  funext z
  by_cases hr1 : r = 1
  · subst r
    exact hFirst s hs z
  · by_contra hn
    have h := (hindex 1 ![s] z r hn).2.1
    simp at h
    have := hSdeg s hs
    have := hnonneg z
    have : (2 : ℤ) * r ≤ N * r := Int.mul_le_mul_of_nonneg_right hN2 (by omega)
    omega

end Laurent

section Instances

variable {K : Type*} [Field K]

/-- The trine collapse, recovered from the abstract wideness theorem with the generators
`e₀, e₁` in degrees zero and one. Same hypotheses as `trineLaurentUnary_eq_zero`. -/
theorem trineLaurentUnary_eq_zero_via_wideness [CharP K 2]
    (c : SingleObject K[T;T⁻¹] (Fin 4))
    (hindex : c.LaurentIndex trinePearlDegree 2) (hboundary : c.BoundaryIdentity)
    (hcurv : ∀ z, c.singleCoeff ![] z = 0)
    (hMorse : ∀ i z, (c.singleCoeff ![i] z).coeff 0 = 0)
    (hFirst : (c.singleCoeff ![1] 0).coeff 1 = 0)
    (hSquare : (c.singleCoeff ![1, 1] 2).coeff 0 ≠ 0)
    (hCube : (c.singleCoeff ![1, 2] 3).coeff 0 ≠ 0) :
    ∀ i z, c.singleCoeff ![i] z = 0 := by
  have hC (i j k : Fin 4) (hk : (k : ℕ) ≠ (i : ℕ) + (j : ℕ)) :
      (c.singleCoeff ![i, j] k).coeff 0 = 0 := by
    by_contra hn
    have h := (hindex 2 ![i, j] k 0 hn).2.1
    simp [Fin.sum_univ_two, trinePearlDegree] at h
    omega
  -- the product of two basis vectors is a multiple of the basis vector in the sum degree
  have hprod (i j k : Fin 4) (hk : (k : ℕ) = (i : ℕ) + (j : ℕ)) :
      c.leadingProduct (Pi.single i 1) (Pi.single j 1) =
        (c.singleCoeff ![i, j] k).coeff 0 • Pi.single k 1 := by
    rw [leadingProduct_single]
    funext z
    by_cases hz : z = k
    · subst hz
      simp
    · rw [hC i j z fun h ↦ hz (Fin.ext (h.trans hk.symm))]
      simp [hz]
  let S : Set (Fin 4 → K) := (fun s ↦ Pi.single s 1) '' {0, 1}
  have h0 : (Pi.single 0 1 : Fin 4 → K) ∈ Submodule.span K S :=
    Submodule.subset_span ⟨0, by simp, rfl⟩
  have h1 : (Pi.single 1 1 : Fin 4 → K) ∈ Submodule.span K S :=
    Submodule.subset_span ⟨1, by simp, rfl⟩
  have hgen : GeneratesUnderProduct c.leadingProduct S := by
    intro p hSp hμ
    have hspan : Submodule.span K S ≤ p := Submodule.span_le.mpr hSp
    have e0 := hspan h0
    have e1 := hspan h1
    have e2 : (Pi.single 2 1 : Fin 4 → K) ∈ p := by
      have h := p.smul_mem ((c.singleCoeff ![1, 1] 2).coeff 0)⁻¹ (hμ _ e1 _ e1)
      rwa [hprod 1 1 2 rfl, smul_smul, inv_mul_cancel₀ hSquare, one_smul] at h
    have e3 : (Pi.single 3 1 : Fin 4 → K) ∈ p := by
      have h := p.smul_mem ((c.singleCoeff ![1, 2] 3).coeff 0)⁻¹ (hμ _ e1 _ e2)
      rwa [hprod 1 2 3 rfl, smul_smul, inv_mul_cancel₀ hCube, one_smul] at h
    rw [eq_top_iff, ← (Pi.basisFun K (Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  refine c.laurentUnary_eq_zero_of_lowDegree_generators trinePearlDegree 2 le_rfl (by decide)
    (fun i ↦ by simp [trinePearlDegree]) hindex hboundary hcurv hMorse {0, 1}
    (fun s hs ↦ by rcases hs with rfl | rfl <;> simp [trinePearlDegree]) hgen ?_
  intro s hs z
  by_contra hn
  have h := (hindex 1 ![s] z 1 hn).2.1
  simp [trinePearlDegree] at h
  rcases hs with rfl | rfl
  · simp at h
    omega
  · have hz : z = 0 := Fin.ext (by simp at h; omega)
    subst hz
    exact hn hFirst

/-- The antidiagonal sphere from the abstract theorem, generated by all of its basis vectors.
Every order vanishes on them by parity, since `N = 4` and the degrees are even. This needs the
boundary identity and zero curvature, which `antidiagonalLaurentUnary_eq_zero` does not. -/
theorem antidiagonalLaurentUnary_eq_zero_via_wideness [CharP K 2]
    (c : SingleObject K[T;T⁻¹] (Fin 2))
    (hindex : c.LaurentIndex antidiagonalPearlDegree 4) (hboundary : c.BoundaryIdentity)
    (hcurv : ∀ z, c.singleCoeff ![] z = 0) :
    ∀ i z, c.singleCoeff ![i] z = 0 := by
  have hpar (r : ℤ) (i z : Fin 2) : (c.singleCoeff ![i] z).coeff r = 0 := by
    by_contra hn
    have h := (hindex 1 ![i] z r hn).2.1
    simp [antidiagonalPearlDegree] at h
    omega
  refine c.laurentUnary_eq_zero_of_generates antidiagonalPearlDegree 4 (by decide) hindex
    hboundary hcurv (hpar 0) (Set.range (Pi.basisFun K (Fin 2))) ?_ ?_
  · intro p hSp _
    rw [eq_top_iff, ← (Pi.basisFun K (Fin 2)).span_eq, Submodule.span_le]
    exact hSp
  · rintro r - - _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply, leadingDifferentialAt_single]
    funext z
    exact hpar r i z

end Instances

end JainFirst.FloerCountData
