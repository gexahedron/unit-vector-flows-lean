module

public import JainFirst.KoszulEndomorphism
public import JainFirst.KoszulEndomorphismTensor
public import JainFirst.KoszulEndomorphismTensorClifford
import all JainFirst.MatrixFactorization
import all JainFirst.KoszulEndomorphism
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic
import all TauCeti.Algebra.Homology.Curved.Duplex
import all TauCeti.Algebra.Homology.Curved.HomComplex
import all TauCeti.Algebra.Homology.Curved.Tensor

/-!
# The `N`-variable Koszul matrix factorization

For data `pᵢ = (aᵢ, vᵢ)`, `i = 0, …, n`, the Koszul factorization of
`w = ∑ᵢ aᵢ (aᵢ vᵢ)` is the iterated tensor product
`K(a₀, v₀) ⊗ (K(a₁, v₁) ⊗ (⋯ ⊗ K(aₙ, vₙ)))` of rank-one factorizations
`K(a, v) = (R --a--> R --a v--> R)`.

* If every `aᵢ` lies in an ideal `I` contained in the Jacobson radical and `R ≠ 0`, the class
  of the identity in `H⁰(End K)` is nonzero.
* The odd endomorphisms `eᵢ = 1 ⊗ ⋯ ⊗ (1, -vᵢ) ⊗ ⋯ ⊗ 1` (with Koszul signs) are cocycles and
  satisfy, at cochain level, `eᵢ eᵢ = -vᵢ · id` and `eᵢ eⱼ + eⱼ eᵢ = 0` for `i ≠ j`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti
open TauCeti.CurvedDuplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.KoszulEndomorphismTensor

universe u

variable {R : Type u} [CommRing R]

/-- The summand `a (a v)` of the potential. -/
def term (p : R × R) : R := p.1 * (p.1 * p.2)

/-- The potential `∑ᵢ aᵢ (aᵢ vᵢ)`, by recursion on the number of variables. -/
def finPotential : (n : ℕ) → (Fin (n + 1) → R × R) → R
  | 0, p => term (p 0)
  | n + 1, p => term (p 0) + finPotential n fun i ↦ p i.succ

theorem finPotential_eq_sum : ∀ (n : ℕ) (p : Fin (n + 1) → R × R),
    finPotential n p = ∑ i, term (p i)
  | 0, p => by simp [finPotential]
  | n + 1, p => by rw [Fin.sum_univ_succ, finPotential, finPotential_eq_sum n]

/-- The `(n+1)`-variable Koszul factorization, an iterated tensor product of rank-one
Koszul factorizations. -/
def koszulTensor : (n : ℕ) → (p : Fin (n + 1) → R × R) →
    TauCeti.MatrixFactorization R (finPotential n p)
  | 0, p => KoszulEndomorphism.koszul (p 0).1 (p 0).2 rfl
  | n + 1, p => TauCeti.MatrixFactorization.tensorObj
      (KoszulEndomorphism.koszul (p 0).1 (p 0).2 rfl) (koszulTensor n fun i ↦ p i.succ)


theorem koszulTensor_succ_obj (n : ℕ) (p : Fin (n + 2) → R × R) :
    (koszulTensor (n + 1) p).obj = CurvedDuplex.tensorObj
      (KoszulEndomorphism.koszul (p 0).1 (p 0).2 rfl).obj
      (koszulTensor n fun i ↦ p i.succ).obj := rfl

section Small

variable {I : Ideal R}

theorem small_koszul_d₀ {a v : R} (ha : a ∈ I) :
    Small I (KoszulEndomorphism.koszul a v (w := a * (a * v)) rfl).obj.d₀ :=
  small_smul ha _

theorem small_koszul_d₁ {a v : R} (ha : a ∈ I) :
    Small I (KoszulEndomorphism.koszul a v (w := a * (a * v)) rfl).obj.d₁ :=
  small_smul (I.mul_mem_right v ha) _

/-- All differentials of the `N`-variable Koszul factorization are `I`-small when every
`aᵢ ∈ I`. -/
theorem small_koszulTensor : ∀ (n : ℕ) (p : Fin (n + 1) → R × R) (_ : ∀ i, (p i).1 ∈ I),
    Small I (koszulTensor n p).obj.d₀ ∧ Small I (koszulTensor n p).obj.d₁
  | 0, p, hp => ⟨small_koszul_d₀ (hp 0), small_koszul_d₁ (hp 0)⟩
  | n + 1, p, hp => by
    obtain ⟨h₀, h₁⟩ := small_koszulTensor n (fun i ↦ p i.succ) fun i ↦ hp i.succ
    exact ⟨small_tensorD₀ (small_koszul_d₀ (hp 0)) (small_koszul_d₁ (hp 0)) h₀ h₁,
      small_tensorD₁ (small_koszul_d₀ (hp 0)) (small_koszul_d₁ (hp 0)) h₀ h₁⟩

end Small

section Nontrivial

theorem nontrivial_iff_id_ne_zero (M : FGModuleCat.{u} R) : Nontrivial M ↔ 𝟙 M ≠ 0 := by
  constructor
  · intro hM h
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    apply hx
    change (𝟙 M : M ⟶ M).hom.hom x = 0
    rw [h]
    rfl
  · intro h
    by_contra hM
    rw [not_nontrivial_iff_subsingleton] at hM
    apply h
    ext x
    exact Subsingleton.elim _ _

theorem nontrivial_of_iso {M N : FGModuleCat.{u} R} (e : M ≅ N) [Nontrivial N] :
    Nontrivial M := by
  rw [nontrivial_iff_id_ne_zero] at *
  intro h
  apply ‹𝟙 N ≠ 0›
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, h]
  simp

theorem nontrivial_biprod_left (M N : FGModuleCat.{u} R) [Nontrivial M] :
    Nontrivial (M ⊞ N : FGModuleCat.{u} R) := by
  rw [nontrivial_iff_id_ne_zero] at *
  intro h
  apply ‹𝟙 M ≠ 0›
  rw [← biprod.inl_fst, ← Category.id_comp biprod.fst, h]
  simp

theorem nontrivial_unit_tensor (B : FGModuleCat.{u} R) [Nontrivial B] :
    Nontrivial (FGModuleCat.of R R ⊗ B : FGModuleCat.{u} R) :=
  nontrivial_of_iso (λ_ B)

/-- The even component of the `N`-variable Koszul factorization is nonzero. -/
theorem nontrivial_koszulTensor_X₀ [Nontrivial R] :
    ∀ (n : ℕ) (p : Fin (n + 1) → R × R), Nontrivial (koszulTensor n p).obj.X₀
  | 0, p => by
    change Nontrivial R
    infer_instance
  | n + 1, p => by
    have := nontrivial_koszulTensor_X₀ n fun i ↦ p i.succ
    have : Nontrivial ((KoszulEndomorphism.koszul (p 0).1 (p 0).2 rfl).obj.X₀ ⊗
        (koszulTensor n fun i ↦ p i.succ).obj.X₀ : FGModuleCat.{u} R) :=
      nontrivial_unit_tensor (koszulTensor n fun i ↦ p i.succ).obj.X₀
    exact nontrivial_biprod_left _ _

end Nontrivial

section Main

variable {I : Ideal R}

/-- **The unit class of the `N`-variable Koszul factorization is nonzero.** If every `aᵢ`
lies in an ideal contained in the Jacobson radical of a nonzero ring, then
`[id] ≠ 0` in `H⁰(End K)`. -/
theorem unitClass_koszulTensor_ne_zero [Nontrivial R] (hI : I ≤ Ideal.jacobson ⊥) (n : ℕ)
    (p : Fin (n + 1) → R × R) (hp : ∀ i, (p i).1 ∈ I) : unitClass (koszulTensor n p) ≠ 0 :=
  unitClass_ne_zero hI (small_koszulTensor n p hp).1 (small_koszulTensor n p hp).2
    (nontrivial_koszulTensor_X₀ n p)

/-- **`H⁰(End K)` is nonzero** for the `N`-variable Koszul factorization. -/
theorem nontrivial_evenEndHomology_koszulTensor [Nontrivial R] (hI : I ≤ Ideal.jacobson ⊥)
    (n : ℕ) (p : Fin (n + 1) → R × R) (hp : ∀ i, (p i).1 ∈ I) :
    Nontrivial ((JainFirst.MatrixFactorization.periodicHom (koszulTensor n p)
      (koszulTensor n p)).homology 0) :=
  ⟨⟨_, 0, unitClass_koszulTensor_ne_zero hI n p hp⟩⟩

end Main

section Generators

/-- The odd generator `e = (1, -v)` of the rank-one factorization `K(a, v)`. -/
def baseGen (q : R × R) :
    OddCochain (KoszulEndomorphism.koszul q.1 q.2 rfl).obj
      (KoszulEndomorphism.koszul q.1 q.2 rfl).obj :=
  (𝟙 (FGModuleCat.of R R), (-q.2) • 𝟙 (FGModuleCat.of R R))

theorem oddDifferential_baseGen (q : R × R) : oddDifferential _ _ (baseGen q) = 0 := by
  rw [oddDifferential_apply]
  ext <;> simp [baseGen, KoszulEndomorphism.koszul, smul_smul]; ring_nf

theorem compOddOdd_baseGen (q : R × R) :
    compOddOdd (baseGen q) (baseGen q) =
      (-q.2) • ((𝟙 _, 𝟙 _) : EvenCochain (KoszulEndomorphism.koszul q.1 q.2 rfl).obj
        (KoszulEndomorphism.koszul q.1 q.2 rfl).obj) := by
  ext <;> simp [baseGen]

/-- The odd generators `eᵢ` of the `N`-variable Koszul factorization:
`e₀ = e ⊗ 1` and `e_{j+1} = 1 ⊗ eⱼ` (with the Koszul sign). -/
def gen : (n : ℕ) → (p : Fin (n + 1) → R × R) → Fin (n + 1) →
    OddCochain (koszulTensor n p).obj (koszulTensor n p).obj
  | 0, p, _ => baseGen (p 0)
  | n + 1, p, i => Fin.cases (oddLeft _ (baseGen (p 0)))
      (fun j ↦ oddRight _ (gen n (fun i ↦ p i.succ) j)) i

theorem gen_succ_zero (n : ℕ) (p : Fin (n + 2) → R × R) :
    gen (n + 1) p 0 = oddLeft _ (baseGen (p 0)) := rfl

theorem gen_succ_succ (n : ℕ) (p : Fin (n + 2) → R × R) (j : Fin (n + 1)) :
    gen (n + 1) p j.succ = oddRight _ (gen n (fun i ↦ p i.succ) j) := rfl

/-- Every `eᵢ` is an odd cocycle of `End K`. -/
theorem oddDifferential_gen :
    ∀ (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)),
      oddDifferential _ _ (gen n p i) = 0
  | 0, p, _ => oddDifferential_baseGen (p 0)
  | n + 1, p, i => by
    cases i using Fin.cases with
    | zero =>
      exact (oddDifferential_oddLeft (baseGen (p 0))).trans
        (by rw [oddDifferential_baseGen, map_zero])
    | succ j =>
      exact (oddDifferential_oddRight (gen n (fun i ↦ p i.succ) j)).trans
        (by rw [oddDifferential_gen n, map_zero])

/-- **Clifford relation, square.** `eᵢ eᵢ = -vᵢ · id` at cochain level. -/
theorem compOddOdd_gen_self :
    ∀ (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)),
      compOddOdd (gen n p i) (gen n p i) =
        (-(p i).2) • ((𝟙 _, 𝟙 _) : EvenCochain (koszulTensor n p).obj (koszulTensor n p).obj)
  | 0, p, i => by
    rw [Fin.fin_one_eq_zero i]
    exact compOddOdd_baseGen (p 0)
  | n + 1, p, i => by
    cases i using Fin.cases with
    | zero =>
      exact (compOddOdd_oddLeft (baseGen (p 0)) (baseGen (p 0))).trans
        (by rw [compOddOdd_baseGen, map_smul, evenLeft_id]; rfl)
    | succ j =>
      exact (compOddOdd_oddRight (gen n (fun i ↦ p i.succ) j) (gen n (fun i ↦ p i.succ) j)).trans
        (by rw [compOddOdd_gen_self n, map_smul, evenRight_id]; rfl)

/-- **Clifford relation, anticommutation.** `eᵢ eⱼ + eⱼ eᵢ = 0` for `i ≠ j`, at cochain
level. -/
theorem compOddOdd_gen_anticomm :
    ∀ (n : ℕ) (p : Fin (n + 1) → R × R) (i j : Fin (n + 1)), i ≠ j →
      compOddOdd (gen n p i) (gen n p j) + compOddOdd (gen n p j) (gen n p i) = 0
  | 0, p, i, j, hij => absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) hij
  | n + 1, p, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l =>
        exact compOddOdd_oddLeft_oddRight (baseGen (p 0)) (gen n (fun i ↦ p i.succ) l)
    | succ k =>
      cases j using Fin.cases with
      | zero =>
        exact (add_comm _ _).trans
          (compOddOdd_oddLeft_oddRight (baseGen (p 0)) (gen n (fun i ↦ p i.succ) k))
      | succ l =>
        have h₁ := compOddOdd_oddRight (X := (KoszulEndomorphism.koszul (p 0).1 (p 0).2 rfl).obj)
          (gen n (fun i ↦ p i.succ) k) (gen n (fun i ↦ p i.succ) l)
        have h₂ := compOddOdd_oddRight (X := (KoszulEndomorphism.koszul (p 0).1 (p 0).2 rfl).obj)
          (gen n (fun i ↦ p i.succ) l) (gen n (fun i ↦ p i.succ) k)
        have h₃ := compOddOdd_gen_anticomm n (fun i ↦ p i.succ) k l (fun h ↦ hij (congrArg Fin.succ h))
        exact (congrArg₂ (· + ·) h₁ h₂).trans (by rw [← map_add, h₃, map_zero])

end Generators

end JainFirst.KoszulEndomorphismTensor
