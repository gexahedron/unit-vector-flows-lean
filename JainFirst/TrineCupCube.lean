module

public import JainFirst.TrineCohomology
import JainFirst.CohomologyScalarExtension
import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Slant
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-!
# The cup cube of the trine

The trine is homeomorphic to the rotation group. If the cube of its degree-one
class vanished, the pullback along multiplication would force two mixed cup
products to cancel. A slant product in degree one detects one mixed term and
annihilates the other. Together with the cohomology ranks, this gives degree-one
generation over any field of characteristic two.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
open TauCeti

namespace JainFirst

private abbrev coeff (k : Type) [Field k] : ModuleCat.{0} k := 𝟙_ (ModuleCat.{0} k)

private abbrev coh (k : Type) [Field k] (X : TopCat.{0}) (n : ℕ) :=
  X.singularCohomology (coeff k) k (coeff k) n

private abbrev hom (k : Type) [Field k] (X : TopCat.{0}) (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (coeff k)).obj X

variable {k : Type} [Field k]

private abbrev cup (X : TopCat.{0}) (k : Type) [Field k] (p q : ℕ) :
    coh k X p →ₗ[k] coh k X q →ₗ[k] coh k X (p + q) :=
  X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl

private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    coh k Y n →ₗ[k] coh k X n :=
  (TopCat.singularCohomologyMap f n).hom

private theorem exists_kronecker_ne_zero (X : TopCat.{0}) {n : ℕ} (a : coh k X n)
    (ha : a ≠ 0) : ∃ x : hom k X n, X.singularKronecker k n a x ≠ 0 := by
  by_contra! h
  apply ha
  apply (X.singularCohomologyDualEquiv (k := k) n).injective
  rw [map_zero]
  ext x
  change X.singularCohomologyDualEquiv n a x = 0
  simpa only [TopCat.singularCohomologyDualEquiv_apply] using h x

private theorem cup_mixed_terms_ne_zero (X : TopCat.{0}) (a : coh k X 1) (b : coh k X 2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    cup (X ⊗ X) k 1 2 (pull (fst X X) 1 a) (pull (snd X X) 2 b) +
      cup (X ⊗ X) k 2 1 (pull (fst X X) 2 b) (pull (snd X X) 1 a) ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_kronecker_ne_zero X a ha
  have hs := congrArg (TopCat.singularSlant k (coeff k) X X (λ_ _).hom 1 2 3 rfl x) h
  rw [map_add, map_zero, TopCat.singularSlant_singularCup_singularCohomologyMap_fst_snd,
    TopCat.singularSlant_singularCup_singularCohomologyMap_fst_snd,
    TopCat.singularSlant_singularCross_leftUnitor,
    TopCat.singularSlant_singularCross_of_ne _ _ _ _ _ _ (by decide : 1 ≠ 2), add_zero] at hs
  exact (smul_ne_zero hx hb) hs

private theorem coeff_mul_comm (k : Type) [Field k] :
    (β_ (coeff k) (coeff k)).hom ≫ (λ_ (coeff k)).hom = (λ_ (coeff k)).hom := by
  change (β_ (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k))).hom ≫
    (λ_ (𝟙_ (ModuleCat k))).hom = (λ_ (𝟙_ (ModuleCat k))).hom
  rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id]

private theorem cup_sq_add (X : TopCat.{0}) (a b : coh k X 1) :
    cup X k 1 1 (a + b) (a + b) = cup X k 1 1 a a + cup X k 1 1 b b := by
  have hc : cup X k 1 1 b a = (-1 : ℤ) • cup X k 1 1 a b := by
    simpa using X.singularCup_gradedComm_tensorUnit k
      (coeff_mul_comm k) rfl a b
  simp only [map_add, LinearMap.add_apply, hc, neg_one_zsmul]
  abel

set_option maxHeartbeats 400000 in
private theorem cup_cube_ne_zero_of_primitive (X : TopCat.{0})
    (m : X ⊗ X ⟶ X) (a : coh k X 1) (ha : a ≠ 0) (hsq : cup X k 1 1 a a ≠ 0)
    (hm : pull m 1 a = pull (fst X X) 1 a + pull (snd X X) 1 a) :
    cup X k 1 2 a (cup X k 1 1 a a) ≠ 0 := by
  intro h
  have he := congrArg (pull m 3) h
  simp only [pull, map_zero] at he
  change TopCat.singularCohomologyMap m 3 (cup X k 1 2 a (cup X k 1 1 a a)) = 0 at he
  rw [← TopCat.singularCup_naturality, ← TopCat.singularCup_naturality] at he
  change cup (X ⊗ X) k 1 2 (pull m 1 a) (cup (X ⊗ X) k 1 1 (pull m 1 a) (pull m 1 a)) = 0 at he
  rw [hm, cup_sq_add] at he
  simp only [map_add, LinearMap.add_apply] at he
  have hfst := congrArg (pull (fst X X) 3) h
  have hsnd := congrArg (pull (snd X X) 3) h
  change TopCat.singularCohomologyMap (fst X X) 3 (cup X k 1 2 a (cup X k 1 1 a a)) = _ at hfst
  change TopCat.singularCohomologyMap (snd X X) 3 (cup X k 1 2 a (cup X k 1 1 a a)) = _ at hsnd
  rw [← TopCat.singularCup_naturality, ← TopCat.singularCup_naturality] at hfst hsnd
  simp only [map_zero] at hfst hsnd
  let a₁ := pull (fst X X) 1 a
  let a₂ := pull (snd X X) 1 a
  let b₁ := cup (X ⊗ X) k 1 1 a₁ a₁
  let b₂ := cup (X ⊗ X) k 1 1 a₂ a₂
  change cup (X ⊗ X) k 1 2 a₁ b₁ + cup (X ⊗ X) k 1 2 a₂ b₁ +
    (cup (X ⊗ X) k 1 2 a₁ b₂ + cup (X ⊗ X) k 1 2 a₂ b₂) = 0 at he
  change cup (X ⊗ X) k 1 2 a₁ b₁ = 0 at hfst
  change cup (X ⊗ X) k 1 2 a₂ b₂ = 0 at hsnd
  have hswap : cup (X ⊗ X) k 1 2 a₂ b₁ = cup (X ⊗ X) k 2 1 b₁ a₂ := by
    simpa using (X ⊗ X).singularCup_gradedComm_tensorUnit k (coeff_mul_comm k) rfl b₁ a₂
  rw [hfst, hsnd, zero_add, add_zero, hswap] at he
  have hb₁ : b₁ = pull (fst X X) 2 (cup X k 1 1 a a) :=
    TopCat.singularCup_naturality _ k _ _ 1 1 2 rfl a a
  have hb₂ : b₂ = pull (snd X X) 2 (cup X k 1 1 a a) :=
    TopCat.singularCup_naturality _ k _ _ 1 1 2 rfl a a
  rw [hb₁, hb₂] at he
  exact cup_mixed_terms_ne_zero X a (cup X k 1 1 a a) ha hsq ((add_comm _ _).trans he)

private theorem pull_comp_apply {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (a : coh k Z n) : pull (f ≫ g) n a = pull f n (pull g n a) := by
  change TopCat.singularCohomologyMap (f ≫ g) n a = _
  rw [TopCat.singularCohomologyMap_comp]
  rfl

private theorem pull_id_apply {X : TopCat.{0}} (n : ℕ) (a : coh k X n) :
    pull (𝟙 X) n a = a := by
  change TopCat.singularCohomologyMap (𝟙 X) n a = a
  rw [TopCat.singularCohomologyMap_id]
  rfl

private theorem pull_const_apply {X : TopCat.{0}} (x : X) (a : coh k X 1) :
    pull (TopCat.const (X := X) x) 1 a = 0 := by
  change TopCat.singularCohomologyMap (TopCat.const x) 1 a = 0
  rw [TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
    (f := TopCat.const x) (ContinuousMap.nullhomotopic_of_constant x) (by decide)]
  rfl

private theorem pull_mul_eq_add (X : TopCat.{0}) (x : X) (m : X ⊗ X ⟶ X)
    (hm₁ : CartesianMonoidalCategory.lift (𝟙 X) (TopCat.const x) ≫ m = 𝟙 X)
    (hm₂ : CartesianMonoidalCategory.lift (TopCat.const x) (𝟙 X) ≫ m = 𝟙 X)
    (h₁ : Module.finrank k (coh k X 1) = 1)
    (h₂ : Module.finrank k (coh k (X ⊗ X) 1) = 2) (a : coh k X 1) :
    pull m 1 a = pull (fst X X) 1 a + pull (snd X X) 1 a := by
  -- Projection pullbacks split restriction to the two axes.
  let i : X ⟶ X ⊗ X := CartesianMonoidalCategory.lift (𝟙 X) (TopCat.const x)
  let j : X ⟶ X ⊗ X := CartesianMonoidalCategory.lift (TopCat.const x) (𝟙 X)
  let r : coh k (X ⊗ X) 1 →ₗ[k] coh k X 1 × coh k X 1 := (pull i 1).prod (pull j 1)
  have hi₁ : i ≫ fst X X = 𝟙 X := lift_fst _ _
  have hi₂ : i ≫ snd X X = TopCat.const x := lift_snd _ _
  have hj₁ : j ≫ fst X X = TopCat.const x := lift_fst _ _
  have hj₂ : j ≫ snd X X = 𝟙 X := lift_snd _ _
  have hr (b c : coh k X 1) : r (pull (fst X X) 1 b + pull (snd X X) 1 c) = (b, c) := by
    change (pull i 1 (pull (fst X X) 1 b + pull (snd X X) 1 c),
      pull j 1 (pull (fst X X) 1 b + pull (snd X X) 1 c)) = (b, c)
    simp only [map_add, ← pull_comp_apply, hi₁, hi₂, hj₁, hj₂,
      pull_id_apply, pull_const_apply, add_zero, zero_add]
  let : Module.Finite k (coh k (X ⊗ X) 1) := Module.finite_of_finrank_pos (by rw [h₂]; decide)
  let : Module.Finite k (coh k X 1) := Module.finite_of_finrank_pos (by rw [h₁]; decide)
  have hfin : Module.finrank k (coh k (X ⊗ X) 1) =
      Module.finrank k (coh k X 1 × coh k X 1) := by
    rw [Module.finrank_prod, h₁, h₂]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := r) hfin).mpr
    (fun ⟨b, c⟩ ↦ ⟨_, hr b c⟩)
  rw [hr]
  change (pull i 1 (pull m 1 a), pull j 1 (pull m 1 a)) = (a, a)
  rw [← pull_comp_apply, ← pull_comp_apply, hm₁, hm₂, pull_id_apply]

private abbrev trineSpace : TopCat.{0} := TopCat.of TrineLevel

private theorem finrank_trine_product_coh_one [CharP k 2] :
    Module.finrank k (coh k (trineSpace ⊗ trineSpace) 1) = 2 := by
  have hrank (n : ℕ) : Module.finrank k (coh k trineSpace n) = if n ≤ 3 then 1 else 0 :=
    finrank_singularCohomology_of_realProjectiveThree
      trineHomeomorphRealProjectiveThree (CharP.cast_eq_zero k 2) n
  have hhom (n : ℕ) : Module.finrank k (hom k trineSpace n) = if n ≤ 3 then 1 else 0 :=
    (trineSpace.finrank_singularCohomology (k := k) n).symm.trans (hrank n)
  let : ∀ n, Module.Finite k (hom k trineSpace n) := fun n ↦
    (trineSpace.finite_singularCohomology_iff n).mp (by
      by_cases hn : n ≤ 3
      · apply Module.finite_of_finrank_pos
        change 0 < Module.finrank k (coh k trineSpace n)
        rw [hrank, ite_eq_left hn]
        decide
      · let := subsingleton_singularCohomology_of_realProjectiveThree
          trineHomeomorphRealProjectiveThree (CharP.cast_eq_zero k 2) (by omega : 3 < n)
        infer_instance)
  let : Module.Projective k (coeff k) := by
    change Module.Projective k k
    infer_instance
  let e := ((singularHomologyFunctor (ModuleCat.{0} k) 1).mapIso
    (λ_ (coeff k))).app (trineSpace ⊗ trineSpace)
  calc
    _ = Module.finrank k (hom k (trineSpace ⊗ trineSpace) 1) :=
      (trineSpace ⊗ trineSpace).finrank_singularCohomology (k := k) 1
    _ = _ := e.toLinearEquiv.finrank_eq.symm
    _ = 2 := by
      rw [TopCat.finrank_singularHomology_tensor]
      change ∑ x ∈ Finset.antidiagonal 1,
        Module.finrank k (hom k trineSpace x.1) * Module.finrank k (hom k trineSpace x.2) = 2
      simp [Finset.Nat.antidiagonal_succ, hhom]

private def trineUnit : trineSpace := trineHomeomorphSO3.symm 1

private def trineMul : trineSpace ⊗ trineSpace ⟶ trineSpace := TopCat.ofHom
  ⟨fun p ↦ trineHomeomorphSO3.symm (trineHomeomorphSO3 p.1 * trineHomeomorphSO3 p.2),
    trineHomeomorphSO3.symm.continuous.comp
      ((trineHomeomorphSO3.continuous.comp continuous_fst).mul
        (trineHomeomorphSO3.continuous.comp continuous_snd))⟩

private theorem pull_trineMul_eq_add [CharP k 2] (a : coh k trineSpace 1) :
    pull trineMul 1 a =
      pull (fst trineSpace trineSpace) 1 a + pull (snd trineSpace trineSpace) 1 a := by
  apply pull_mul_eq_add trineSpace trineUnit
  · apply TopCat.ext
    intro x
    change trineHomeomorphSO3.symm (trineHomeomorphSO3 x *
      trineHomeomorphSO3 (trineHomeomorphSO3.symm 1)) = x
    simp
  · apply TopCat.ext
    intro x
    change trineHomeomorphSO3.symm (trineHomeomorphSO3 (trineHomeomorphSO3.symm 1) *
      trineHomeomorphSO3 x) = x
    simp
  · exact finrank_singularCohomology_of_realProjectiveThree trineHomeomorphRealProjectiveThree
      (CharP.cast_eq_zero k 2) 1
  · exact finrank_trine_product_coh_one

set_option maxHeartbeats 400000 in
/-- The cube of any nonzero mod-two cohomology class of degree one on the trine is nonzero. -/
theorem trine_singularCup_cube_ne_zero
    {w : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1} (hw : w ≠ 0) :
    (TopCat.of TrineLevel).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 2 3 rfl w
      ((TopCat.of TrineLevel).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w) ≠ 0 := by
  change cup trineSpace (ZMod 2) 1 2 w (cup trineSpace (ZMod 2) 1 1 w w) ≠ 0
  apply cup_cube_ne_zero_of_primitive trineSpace trineMul w hw
  · exact fun h ↦ hw (trine_singularCup_self_eq_zero_iff.mp h)
  · exact pull_trineMul_eq_add w

/-- Over a field of characteristic two, the first three positive-degree cohomology
groups of the trine are spanned by a degree-one class, its square, and its cube,
respectively. -/
theorem trine_singularCohomology_generated_in_positive_degrees (K : Type) [Field K] [CharP K 2] :
    ∃ w : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} K))
      K (𝟙_ (ModuleCat.{0} K)) 1,
      (∀ b : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} K))
        K (𝟙_ (ModuleCat.{0} K)) 1, ∃ c : K, c • w = b) ∧
      (∀ b : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} K))
        K (𝟙_ (ModuleCat.{0} K)) 2, ∃ c : K,
        c • (TopCat.of TrineLevel).singularCup K (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w = b) ∧
      (∀ b : (TopCat.of TrineLevel).singularCohomology (𝟙_ (ModuleCat.{0} K))
        K (𝟙_ (ModuleCat.{0} K)) 3, ∃ c : K,
        c • (TopCat.of TrineLevel).singularCup K (λ_ _).inv (λ_ _).hom 1 2 3 rfl w
          ((TopCat.of TrineLevel).singularCup K (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w) = b) := by
  let : Nontrivial (coh (ZMod 2) trineSpace 1) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0)
      (finrank_singularCohomology_of_realProjectiveThree trineHomeomorphRealProjectiveThree
        (CharP.cast_eq_zero (ZMod 2) 2) 1)
  obtain ⟨a, ha⟩ := exists_ne (0 : coh (ZMod 2) trineSpace 1)
  obtain ⟨w, hsq⟩ := exists_singularCup_self_ne_zero_of_charTwo (K := K) trineSpace
    ⟨a, fun h ↦ ha (trine_singularCup_self_eq_zero_iff.mp h)⟩
  have hw : w ≠ 0 := fun h ↦ hsq (by simp [h])
  have hcube := cup_cube_ne_zero_of_primitive trineSpace trineMul w hw hsq
    (pull_trineMul_eq_add w)
  have hdim (n : ℕ) (hn : n ≤ 3) : Module.finrank K (coh K trineSpace n) = 1 :=
    (finrank_singularCohomology_of_realProjectiveThree trineHomeomorphRealProjectiveThree
      (CharP.cast_eq_zero K 2) n).trans (ite_eq_left hn)
  exact ⟨w, exists_smul_eq_of_finrank_eq_one (hdim 1 (by decide)) hw,
    exists_smul_eq_of_finrank_eq_one (hdim 2 (by decide)) hsq,
    exists_smul_eq_of_finrank_eq_one (hdim 3 (by decide)) hcube⟩

end JainFirst
