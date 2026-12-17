module

public import JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorizationDG
import all JainFirst.ParityDGCategory
import Mathlib.Tactic.FinCases

/-!
# Matrix cochains as linear maps on the total module

The four blocks of a matrix-factorization cochain are exactly a linear map between
the total modules. The DG differential is the unsigned commutator. This description
uses the given matrix factorizations and requires no cochain unit in a Floer model.
-/

public noncomputable section

open CategoryTheory TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4.AlgebraFunctor

universe u v

variable {R : Type v} [CommRing R] [CharP R 2] {P : Type u} {w : R}
  (A : P → TauCeti.MatrixFactorization R w)

/-- The sum of the even and odd modules of a given matrix factorization. -/
abbrev Total (X : P) :=
  (MatrixFactorization.toModuleDuplex (A X)).X₀ ×
    (MatrixFactorization.toModuleDuplex (A X)).X₁

/-- The differential on the total module. -/
def totalDifferential (X : P) : Total A X →ₗ[R] Total A X :=
  (((MatrixFactorization.toModuleDuplex (A X)).d₁.hom).comp (LinearMap.snd R _ _)).prod
    (((MatrixFactorization.toModuleDuplex (A X)).d₀.hom).comp (LinearMap.fst R _ _))

/-- Interpret the four blocks of a DG cochain as a linear map on total modules. -/
def evaluate (X Y : P) :
    CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex (A X) (A Y) →ₗ[R]
      Total A X →ₗ[R] Total A Y :=
  LinearMap.mk₂ R (fun c a ↦
    (c.1.1.hom a.1 + c.2.2.hom a.2, c.2.1.hom a.1 + c.1.2.hom a.2))
    (by
      intros
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, ModuleCat.hom_add, LinearMap.add_apply] <;> abel)
    (by
      intros
      apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, ModuleCat.hom_smul,
          LinearMap.smul_apply, smul_add])
    (by intros; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel)
    (by intros; apply Prod.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])

private def ofMap (X Y : P) : (Total A X →ₗ[R] Total A Y) →ₗ[R]
    (MatrixFactorization.dgQuiver w).hom (A X) (A Y) where
  toFun f :=
    ((ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ f ∘ₗ LinearMap.inl R _ _),
        ModuleCat.ofHom (LinearMap.snd R _ _ ∘ₗ f ∘ₗ LinearMap.inr R _ _)),
      (ModuleCat.ofHom (LinearMap.snd R _ _ ∘ₗ f ∘ₗ LinearMap.inl R _ _),
        ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ f ∘ₗ LinearMap.inr R _ _)))
  map_add' f g := by
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    rfl
  map_smul' r f := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul]
    rfl

omit [CharP R 2] in
private theorem evaluate_ofMap (X Y : P) (f : Total A X →ₗ[R] Total A Y) :
    evaluate A X Y (ofMap A X Y f) = f := by
  apply LinearMap.ext
  intro a
  apply Prod.ext
  · change (f (a.1, 0)).1 + (f (0, a.2)).1 = (f a).1
    rw [← Prod.fst_add, ← map_add]
    simp
  · change (f (a.1, 0)).2 + (f (0, a.2)).2 = (f a).2
    rw [← Prod.snd_add, ← map_add]
    simp

omit [CharP R 2] in
private theorem ofMap_evaluate (X Y : P)
    (c : (MatrixFactorization.dgQuiver w).hom (A X) (A Y)) :
    ofMap A X Y (evaluate A X Y c) = c := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro a
  · change c.1.1.hom a + c.2.2.hom 0 = _
    simp
  · change c.2.1.hom 0 + c.1.2.hom a = _
    simp
  · change c.2.1.hom a + c.1.2.hom 0 = _
    simp
  · change c.1.1.hom 0 + c.2.2.hom a = _
    simp

/-- All four parity blocks are recovered from evaluation, with no closedness assumption. -/
def matrixCochainEquiv (X Y : P) :
    (MatrixFactorization.dgQuiver w).hom (A X) (A Y) ≃ₗ[R]
      (Total A X →ₗ[R] Total A Y) :=
  { evaluate A X Y with
    invFun := ofMap A X Y
    left_inv := ofMap_evaluate A X Y
    right_inv := evaluate_ofMap A X Y }

omit [CharP R 2] in
private theorem totalDifferential_apply (X : P) (a : Total A X) :
    totalDifferential A X a =
      ((MatrixFactorization.toModuleDuplex (A X)).d₁.hom a.2,
        (MatrixFactorization.toModuleDuplex (A X)).d₀.hom a.1) := rfl

private theorem neg_self {M : Type*} [AddCommGroup M] [Module R M] (a : M) :
    -a = a := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R a, CharTwo.two_eq_zero, zero_smul]

/-- The MF Hom differential becomes `d_Y f + f d_X` on total modules. -/
theorem matrixCochainEquiv_differential (X Y : P)
    (c : (MatrixFactorization.dgQuiver w).hom (A X) (A Y)) :
    matrixCochainEquiv A X Y ((MatrixFactorization.dgCategory w).d (A X) (A Y) c) =
      totalDifferential A Y ∘ₗ matrixCochainEquiv A X Y c +
        matrixCochainEquiv A X Y c ∘ₗ totalDifferential A X := by
  change evaluate A X Y (CurvedDuplexDG.differential
    MatrixFactorization.toModuleDuplex (A X) (A Y) c) = _
  apply LinearMap.ext
  intro a
  apply Prod.ext <;>
    simp only [matrixCochainEquiv, LinearEquiv.coe_mk, evaluate, LinearMap.mk₂_apply,
      CurvedDuplexDG.differential_apply, CurvedDuplex.oddDifferential_apply,
      CurvedDuplex.evenDifferential_apply, totalDifferential_apply, Prod.fst_add, Prod.snd_add,
      LinearMap.comp_apply, LinearMap.add_apply,
      ModuleCat.hom_add, ModuleCat.hom_comp, map_add,
      sub_eq_add_neg, neg_self (R := R)] <;> abel

/-- MF composition becomes composition of linear maps, in path order. -/
theorem matrixCochainEquiv_composition (X Y Z : P)
    (c : (MatrixFactorization.dgQuiver w).hom (A X) (A Y))
    (c' : (MatrixFactorization.dgQuiver w).hom (A Y) (A Z)) :
    matrixCochainEquiv A X Z
      ((MatrixFactorization.dgCategory w).comp (A X) (A Y) (A Z) c c') =
        matrixCochainEquiv A Y Z c' ∘ₗ matrixCochainEquiv A X Y c := by
  change evaluate A X Z (CurvedDuplexDG.composition
    MatrixFactorization.toModuleDuplex (A X) (A Y) (A Z) c c') = _
  apply LinearMap.ext
  intro a
  apply Prod.ext <;>
    simp only [matrixCochainEquiv, LinearEquiv.coe_mk, evaluate, LinearMap.mk₂_apply,
      CurvedDuplexDG.composition_apply, Prod.fst_add, Prod.snd_add,
      CurvedDuplex.compEvenEven_fst, CurvedDuplex.compEvenEven_snd,
      CurvedDuplex.compEvenOdd_fst, CurvedDuplex.compEvenOdd_snd,
      CurvedDuplex.compOddEven_fst, CurvedDuplex.compOddEven_snd,
      CurvedDuplex.compOddOdd_fst, CurvedDuplex.compOddOdd_snd,
      ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      map_add] <;> abel

/-- The DG identity is the identity on the total module. -/
theorem matrixCochainEquiv_id (X : P) :
    matrixCochainEquiv A X X ((MatrixFactorization.dgCategory w).id (A X)) =
      LinearMap.id := by
  change evaluate A X X (CurvedDuplex.idEven
    (MatrixFactorization.toModuleDuplex (A X)), 0) = LinearMap.id
  apply LinearMap.ext
  intro a
  apply Prod.ext <;>
    simp [evaluate, CurvedDuplex.idEven_fst, CurvedDuplex.idEven_snd]

end JainFirst.Floer.V4.AlgebraFunctor
