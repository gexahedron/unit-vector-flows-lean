module

public import JainFirst.Unconditional.Torus.PiKronecker
public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# S2: the Kronecker basis of the endomorphisms of the factorwise Koszul factorization

For the rank-two Koszul factor `Δ = [[0, t u], [t u', 0]]` (`false` = even corner) with `u'`
a unit and `c = u'⁻¹`, the four matrices

* `b (false, false) = 1`, `b (false, true) = ε = [[0, u], [u', 0]]` (cycles),
* `b (true, false) = O = c E_{false,true}`, `b (true, true) = N' = diag (0, 1)` (null carriers)

form a basis of `Matrix Bool Bool R`, and in characteristic two
`Δ b (true, s) + b (true, s) Δ = t b (false, s)`, `Δ b (false, s) + b (false, s) Δ = 0`.

Over a finite index type `ι` the Kronecker products `Θ τ = ⊗ᵢ b (τ i)`, `τ : ι → Bool × Bool`,
form a basis of `Matrix (ι → Bool) (ι → Bool) R` (explicit coordinates `koszulCoord`, inverse
`koszulSynth`), and the `End` differential `φ ↦ δ φ + φ δ` of `δ = ∑ᵢ localOp i Δᵢ` acts on
coordinates by the Koszul boundary `koszulBoundary` in the first components:
`(∂ a) τ = ∑_{i, (τ i).1 = false} tᵢ a (τ[i ↦ (true, (τ i).2)])`.
So `End` of the factorwise Koszul matrix factorization is `⊕_σ Koszul(t)` (`σ = snd ∘ τ`).
This is package S2 of `research/agents/gate7/STATE.md`; the evaluation theorem (S3) is in
`JainFirst.Unconditional.Torus.KoszulEvaluation`.
-/

@[expose] public section

open Matrix Finset Function

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false

section Factor

variable {R : Type*} [CommRing R]

/-- The null carrier `N' = diag (0, 1)`. -/
def koszulNullTrue : Matrix Bool Bool R :=
  Matrix.of fun y x ↦ if y = true ∧ x = true then 1 else 0

/-- The factor basis: `(false, false) ↦ 1`, `(false, true) ↦ ε`, `(true, false) ↦ O`,
`(true, true) ↦ N'`. -/
def koszulBasis (u u' c : R) (k : Bool × Bool) : Matrix Bool Bool R :=
  if k.1 then (if k.2 then koszulNullTrue else koszulNullOdd c)
  else (if k.2 then koszulOdd u u' else 1)

/-- The basis as a matrix: column `k` is the vectorized basis matrix `b k`. -/
def koszulFrame (u u' c : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  fun p k ↦ koszulBasis u u' c k p.1 p.2

/-- The coordinate functionals of the factor basis: row `k` is the coefficient of `b k`. -/
def koszulDual (u u' c : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  fun k p ↦
    if k.1 then
      (if k.2 then (if p = (true, true) then 1 else if p = (false, false) then -1 else 0)
       else (if p = (false, true) then u' else if p = (true, false) then -u else 0))
    else
      (if k.2 then (if p = (true, false) then c else 0)
       else (if p = (false, false) then 1 else 0))

theorem koszulBasis_apply (u u' c : R) (k : Bool × Bool) (a b : Bool) :
    koszulBasis u u' c k a b = koszulFrame u u' c (a, b) k := rfl

variable {u u' c : R}

theorem koszulDual_mul_koszulFrame (hc : c * u' = 1) :
    koszulDual u u' c * koszulFrame u u' c = 1 := by
  ext ⟨k₁, k₂⟩ ⟨k₁', k₂'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases k₁ <;> cases k₂ <;> cases k₁' <;> cases k₂' <;>
    simp [koszulDual, koszulFrame, koszulBasis, koszulNullTrue, koszulNullOdd, koszulOdd] <;>
    first
    | linear_combination hc
    | ring

theorem koszulFrame_mul_koszulDual (hc : c * u' = 1) :
    koszulFrame u u' c * koszulDual u u' c = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [koszulDual, koszulFrame, koszulBasis, koszulNullTrue, koszulNullOdd, koszulOdd] <;>
    first
    | linear_combination hc
    | linear_combination u * hc
    | ring

variable (t : R)

theorem koszulFactor_anticomm_nullTrue :
    koszulFactor t u u' * koszulNullTrue + koszulNullTrue * koszulFactor t u u' =
      t • koszulOdd u u' := by
  ext y x
  cases y <;> cases x <;>
    simp [koszulFactor, koszulOdd, koszulNullTrue, Matrix.mul_apply]

variable [CharP R 2]

/-- **Factor differential on the basis.** In characteristic two,
`Δ b k + b k Δ = t b (false, k.2)` if `k.1`, and `0` otherwise. -/
theorem koszulFactor_anticomm_basis (hc : c * u' = 1) (k : Bool × Bool) :
    koszulFactor t u u' * koszulBasis u u' c k + koszulBasis u u' c k * koszulFactor t u u' =
      if k.1 then t • koszulBasis u u' c (false, k.2) else 0 := by
  obtain ⟨k₁, k₂⟩ := k
  cases k₁ <;> cases k₂ <;> simp only [koszulBasis, ite_true, ite_false, Bool.false_eq_true]
  · exact koszulFactor_anticomm_one t u u'
  · exact koszulFactor_anticomm_odd t u u'
  · exact koszulFactor_anticomm_nullOdd t u u' c hc
  · exact koszulFactor_anticomm_nullTrue t

end Factor

section Kronecker

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Rectangular Kronecker multiplication.** -/
theorem sum_prod_mul_prod {β γ δ : Type*} [Fintype γ] (A : ι → β → γ → R)
    (B : ι → γ → δ → R) (b : ι → β) (d : ι → δ) :
    ∑ z : ι → γ, (∏ i, A i (b i) (z i)) * (∏ i, B i (z i) (d i)) =
      ∏ i, ∑ g, A i (b i) g * B i g (d i) := by
  rw [Fintype.prod_sum (fun i g ↦ A i (b i) g * B i g (d i))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- A product of identity entries is the identity entry of the product index. -/
theorem prod_one_apply {α : Type*} [DecidableEq α] (p q : ι → α) :
    ∏ i, (1 : Matrix α α R) (p i) (q i) = if p = q then 1 else 0 := by
  have h := congrFun (congrFun (piKron_one (ι := ι) (α := α) (R := R)) p) q
  rw [piKron_apply] at h
  rw [h, Matrix.one_apply]

variable (u u' c : ι → R)

/-- The Kronecker basis element `Θ τ = ⊗ᵢ b (τ i)`. -/
def koszulTheta (τ : ι → Bool × Bool) : Matrix (ι → Bool) (ι → Bool) R :=
  piKron fun i ↦ koszulBasis (u i) (u' i) (c i) (τ i)

omit [DecidableEq ι] in
theorem koszulTheta_apply (τ : ι → Bool × Bool) (y x : ι → Bool) :
    koszulTheta u u' c τ y x = ∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ i) := rfl

/-- Coordinates of a matrix in the Kronecker basis. -/
def koszulCoord : Matrix (ι → Bool) (ι → Bool) R →ₗ[R] ((ι → Bool × Bool) → R) where
  toFun φ τ := ∑ y, ∑ x, (∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y i, x i)) * φ y x
  map_add' φ ψ := by
    ext τ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    ext τ
    simp [Finset.mul_sum, mul_left_comm]

/-- The matrix with given coordinates. -/
def koszulSynth : ((ι → Bool × Bool) → R) →ₗ[R] Matrix (ι → Bool) (ι → Bool) R where
  toFun a := ∑ τ, a τ • koszulTheta u u' c τ
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

theorem koszulSynth_apply (a : (ι → Bool × Bool) → R) :
    koszulSynth u u' c a = ∑ τ, a τ • koszulTheta u u' c τ := rfl

theorem koszulSynth_apply_apply (a : (ι → Bool × Bool) → R) (y x : ι → Bool) :
    koszulSynth u u' c a y x = ∑ τ, a τ * koszulTheta u u' c τ y x := by
  rw [koszulSynth_apply, Matrix.sum_apply]
  rfl

variable {u u' c}

omit [Fintype ι] [DecidableEq ι] in
theorem pair_funext_iff (y x y' x' : ι → Bool) :
    ((fun i ↦ (y i, x i)) = fun i ↦ (y' i, x' i)) ↔ y' = y ∧ x' = x := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ (congrArg Prod.fst (congrFun h i)).symm,
      funext fun i ↦ (congrArg Prod.snd (congrFun h i)).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The Kronecker family spans.** -/
theorem koszulSynth_koszulCoord (hc : ∀ i, c i * u' i = 1) (φ : Matrix (ι → Bool) (ι → Bool) R) :
    koszulSynth u u' c (koszulCoord u u' c φ) = φ := by
  ext y x
  rw [koszulSynth_apply_apply]
  have key (y' x' : ι → Bool) :
      ∑ τ : ι → Bool × Bool, (∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ i)) *
          ∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y' i, x' i) =
        if y' = y ∧ x' = x then 1 else 0 := by
    have h := sum_prod_mul_prod (fun i (p : Bool × Bool) (k : Bool × Bool) ↦
      koszulFrame (u i) (u' i) (c i) p k)
      (fun i k (p : Bool × Bool) ↦ koszulDual (u i) (u' i) (c i) k p)
      (fun i ↦ (y i, x i)) (fun i ↦ (y' i, x' i))
    rw [h]
    simp only [← Matrix.mul_apply, koszulFrame_mul_koszulDual (hc _)]
    rw [prod_one_apply (fun i ↦ (y i, x i)) (fun i ↦ (y' i, x' i))]
    simp only [pair_funext_iff]
  calc ∑ τ, koszulCoord u u' c φ τ * koszulTheta u u' c τ y x
      = ∑ τ : ι → Bool × Bool, ∑ y' : ι → Bool, ∑ x' : ι → Bool, φ y' x' *
          ((∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ i)) *
            ∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y' i, x' i)) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [koszulCoord, LinearMap.coe_mk, AddHom.coe_mk, koszulTheta_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
        ring
    _ = ∑ y' : ι → Bool, ∑ x' : ι → Bool, ∑ τ : ι → Bool × Bool, φ y' x' *
          ((∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ i)) *
            ∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y' i, x' i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ y' : ι → Bool, ∑ x' : ι → Bool, φ y' x' * if y' = y ∧ x' = x then 1 else 0 := by
        refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [← Finset.mul_sum, key]
    _ = φ y x := by
        rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'
          simp [hx']
        · simp
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun x' _ ↦ ?_
          simp [hy']
        · simp

/-- **The Kronecker family is independent.** -/
theorem koszulCoord_koszulSynth (hc : ∀ i, c i * u' i = 1) (a : (ι → Bool × Bool) → R) :
    koszulCoord u u' c (koszulSynth u u' c a) = a := by
  ext τ
  have key (τ' : ι → Bool × Bool) :
      ∑ y : ι → Bool, ∑ x : ι → Bool,
        (∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y i, x i)) *
          ∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ' i) =
        if τ' = τ then 1 else 0 := by
    have hx (y : ι → Bool) : ∑ x : ι → Bool,
        (∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y i, x i)) *
          ∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ' i) =
        ∏ i, ∑ b : Bool, koszulDual (u i) (u' i) (c i) (τ i) (y i, b) *
          koszulFrame (u i) (u' i) (c i) (y i, b) (τ' i) := by
      rw [Fintype.prod_sum (fun i (b : Bool) ↦ koszulDual (u i) (u' i) (c i) (τ i) (y i, b) *
        koszulFrame (u i) (u' i) (c i) (y i, b) (τ' i))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hx]
    rw [← Fintype.prod_sum (fun i (a : Bool) ↦ ∑ b : Bool,
      koszulDual (u i) (u' i) (c i) (τ i) (a, b) * koszulFrame (u i) (u' i) (c i) (a, b) (τ' i))]
    have h1 (i : ι) : ∑ a : Bool, ∑ b : Bool,
        koszulDual (u i) (u' i) (c i) (τ i) (a, b) * koszulFrame (u i) (u' i) (c i) (a, b) (τ' i) =
        (1 : Matrix (Bool × Bool) (Bool × Bool) R) (τ i) (τ' i) := by
      rw [← koszulDual_mul_koszulFrame (hc i), Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [h1]
    rw [prod_one_apply τ τ']
    simp only [eq_comm]
  calc koszulCoord u u' c (koszulSynth u u' c a) τ
      = ∑ y : ι → Bool, ∑ x : ι → Bool, ∑ τ' : ι → Bool × Bool, a τ' *
          ((∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y i, x i)) *
            ∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ' i)) := by
        simp only [koszulCoord, LinearMap.coe_mk, AddHom.coe_mk, koszulSynth_apply_apply,
          koszulTheta_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun τ' _ ↦ ?_
        ring
    _ = ∑ τ' : ι → Bool × Bool, ∑ y : ι → Bool, ∑ x : ι → Bool, a τ' *
          ((∏ i, koszulDual (u i) (u' i) (c i) (τ i) (y i, x i)) *
            ∏ i, koszulFrame (u i) (u' i) (c i) (y i, x i) (τ' i)) := by
        conv_lhs => enter [2, y]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ τ' : ι → Bool × Bool, a τ' * if τ' = τ then 1 else 0 := by
        refine Finset.sum_congr rfl fun τ' _ ↦ ?_
        rw [← key τ', Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
    _ = a τ := by simp

/-- The coordinate map is a linear equivalence. -/
def koszulCoordEquiv (hc : ∀ i, c i * u' i = 1) :
    Matrix (ι → Bool) (ι → Bool) R ≃ₗ[R] ((ι → Bool × Bool) → R) :=
  LinearEquiv.ofLinearMap (koszulCoord u u' c) (koszulSynth u u' c)
    (LinearMap.ext (koszulCoord_koszulSynth hc)) (LinearMap.ext (koszulSynth_koszulCoord hc))

theorem koszulSynth_injective (hc : ∀ i, c i * u' i = 1) :
    Function.Injective (koszulSynth (R := R) u u' c) := fun a b h ↦ by
  rw [← koszulCoord_koszulSynth hc a, h, koszulCoord_koszulSynth hc]

end Kronecker

section Differential

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The factorwise Koszul differential `δ = ∑ᵢ localOp i Δᵢ`. -/
def koszulDiff (t u u' : ι → R) : Matrix (ι → Bool) (ι → Bool) R :=
  ∑ i, localOp i (koszulFactor (t i) (u i) (u' i))

/-- The differential of the `End` complex: `φ ↦ δ φ + φ δ` (characteristic two, no signs). -/
def endDiff {n : Type*} [Fintype n] (δ : Matrix n n R) : Matrix n n R →ₗ[R] Matrix n n R where
  toFun φ := δ * φ + φ * δ
  map_add' φ ψ := by rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]
  map_smul' r φ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add]

theorem endDiff_apply {n : Type*} [Fintype n] (δ φ : Matrix n n R) :
    endDiff δ φ = δ * φ + φ * δ := rfl

/-- The Koszul boundary on Kronecker coordinates. -/
def koszulBoundary (t : ι → R) : ((ι → Bool × Bool) → R) →ₗ[R] ((ι → Bool × Bool) → R) where
  toFun a τ := ∑ i, if (τ i).1 then 0 else t i * a (update τ i (true, (τ i).2))
  map_add' a b := by
    ext τ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  map_smul' r a := by
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring

theorem koszulBoundary_apply (t : ι → R) (a : (ι → Bool × Bool) → R) (τ : ι → Bool × Bool) :
    koszulBoundary t a τ =
      ∑ i, if (τ i).1 then 0 else t i * a (update τ i (true, (τ i).2)) := rfl

variable [CharP R 2] {t u u' c : ι → R}

omit [CharP R 2] in
theorem koszulTheta_update (τ : ι → Bool × Bool) (i : ι) (k : Bool × Bool) :
    koszulTheta u u' c (update τ i k) =
      piKron (update (fun j ↦ koszulBasis (u j) (u' j) (c j) (τ j)) i
        (koszulBasis (u i) (u' i) (c i) k)) := by
  rw [koszulTheta]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

/-- **`End` differential on the Kronecker basis.** -/
theorem endDiff_koszulTheta (hc : ∀ i, c i * u' i = 1) (τ : ι → Bool × Bool) :
    endDiff (koszulDiff t u u') (koszulTheta u u' c τ) =
      ∑ i, if (τ i).1 then t i • koszulTheta u u' c (update τ i (false, (τ i).2)) else 0 := by
  rw [endDiff_apply, koszulDiff, koszulTheta, sum_localOp_anticomm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [koszulFactor_anticomm_basis (t i) (hc i)]
  split_ifs with h
  · rw [koszulTheta_update, piKron_update_smul]
  · ext y x
    rw [piKron_update_apply, Matrix.zero_apply, zero_mul, Matrix.zero_apply]

/-- The flip of the first component at one factor, an involution of Kronecker indices. -/
def flipAt (i : ι) (τ : ι → Bool × Bool) : ι → Bool × Bool :=
  update τ i (!(τ i).1, (τ i).2)

omit [Fintype ι] [CommRing R] [CharP R 2] in
theorem flipAt_flipAt (i : ι) (τ : ι → Bool × Bool) : flipAt i (flipAt i τ) = τ := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt]
  · simp [flipAt, update_of_ne hj]

/-- **The `End` differential in Kronecker coordinates is the Koszul boundary.** -/
theorem endDiff_koszulSynth (hc : ∀ i, c i * u' i = 1) (a : (ι → Bool × Bool) → R) :
    endDiff (koszulDiff t u u') (koszulSynth u u' c a) =
      koszulSynth u u' c (koszulBoundary t a) := by
  rw [koszulSynth_apply, map_sum, koszulSynth_apply]
  simp_rw [map_smul, endDiff_koszulTheta hc, Finset.smul_sum, koszulBoundary_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : Equiv.Perm (ι → Bool × Bool) :=
    ⟨flipAt i, flipAt i, flipAt_flipAt i, flipAt_flipAt i⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change a (flipAt i τ) • (if (flipAt i τ i).1 then
      t i • koszulTheta u u' c (update (flipAt i τ) i (false, (flipAt i τ i).2)) else 0) =
    (if (τ i).1 then 0 else t i * a (update τ i (true, (τ i).2))) • koszulTheta u u' c τ
  have hfi : flipAt i τ i = (!(τ i).1, (τ i).2) := by simp [flipAt]
  rw [hfi]
  cases h : (τ i).1
  · have h1 : flipAt i τ = update τ i (true, (τ i).2) := by
      simp only [flipAt, h, Bool.not_false]
    have h2 : update (flipAt i τ) i (false, (τ i).2) = τ := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [flipAt, ← h]
      · simp [flipAt, update_of_ne hj]
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, smul_smul]
    rw [h2, h1, mul_comm]
  · simp

end Differential

end JainFirst.Unconditional.Torus
