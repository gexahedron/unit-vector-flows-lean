module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Extending coefficients on a nonzero cup square

Singular cochains are functions of singular simplices. A split inclusion of
coefficient fields takes a cocycle with nonzero cup square to a cocycle with
nonzero cup square, because an additive retraction commutes with coboundaries.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Simplicial

namespace JainFirst

private abbrev cochains (X : TopCat.{0}) (k : Type) [Field k] :=
  X.singularCochainComplex (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))

private abbrev values (X : TopCat.{0}) (k : Type) [Field k] (n : ℕ) :
    (cochains X k).X n ≃ₗ[ℤ] ((TopCat.toSSet.obj X) _⦋n⦌ → k) :=
  cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj X) n

variable {k K : Type} [Field k] [Field K]

private def mapCochain (X : TopCat.{0}) (f : k →+ K) (n : ℕ)
    (a : (cochains X k).X n) : (cochains X K).X n :=
  (values X K n).symm fun σ ↦ f (values X k n a σ)

private lemma values_mapCochain (X : TopCat.{0}) (f : k →+ K) (n : ℕ)
    (a : (cochains X k).X n) :
    values X K n (mapCochain X f n a) = fun σ ↦ f (values X k n a σ) :=
  (values X K n).apply_symm_apply _

private lemma mapCochain_zero (X : TopCat.{0}) (f : k →+ K) (n : ℕ) :
    mapCochain X f n 0 = 0 := by
  apply (values X K n).injective
  rw [values_mapCochain, map_zero]
  funext σ
  simp only [map_zero, Pi.zero_apply]

private lemma mapCochain_d (X : TopCat.{0}) (f : k →+ K) (n : ℕ)
    (a : (cochains X k).X n) :
    mapCochain X f (n + 1) ((cochains X k).d n (n + 1) a) =
      (cochains X K).d n (n + 1) (mapCochain X f n a) := by
  apply (values X K (n + 1)).injective
  funext σ
  rw [values_mapCochain]
  change f (values X k (n + 1)
    (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ a) σ) =
    values X K (n + 1) (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of K K)).d
      (n + 1) n ≫ mapCochain X f n a) σ
  have hd (k : Type) [Field k] (a : (cochains X k).X n) :
      values X k (n + 1) (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).d
        (n + 1) n ≫ a) σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          values X k n a ((TopCat.toSSet.obj X).δ i σ) :=
    cochainValuesEquiv_d k (ModuleCat.of k k) (TopCat.toSSet.obj X) n a σ
  rw [hd, hd, values_mapCochain, map_sum]
  simp only [map_zsmul]

private lemma mapCochain_leftInverse (X : TopCat.{0}) (f : k →+ K) (g : K →+ k)
    (h : Function.LeftInverse g f) (n : ℕ) (a : (cochains X k).X n) :
    mapCochain X g n (mapCochain X f n a) = a := by
  apply (values X k n).injective
  rw [values_mapCochain, values_mapCochain]
  funext σ
  exact h _

private abbrev cupCochain (X : TopCat.{0}) (k : Type) [Field k] (p q : ℕ) :
    (cochains X k).X p →ₗ[k] (cochains X k).X q →ₗ[k] (cochains X k).X (p + q) :=
  ChainComplex.cupCochain k (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} k))).inv)
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q (p + q) rfl

private lemma mapCochain_cup (X : TopCat.{0}) (f : k →+* K) (p q : ℕ)
    (a : (cochains X k).X p) (b : (cochains X k).X q) :
    mapCochain X f.toAddMonoidHom (p + q) (cupCochain X k p q a b) =
      cupCochain X K p q (mapCochain X f.toAddMonoidHom p a)
        (mapCochain X f.toAddMonoidHom q b) := by
  apply (values X K (p + q)).injective
  funext σ
  rw [values_mapCochain]
  change f (values X k (p + q) (cupCochain X k p q a b) σ) = _
  have hc (k : Type) [Field k] (a : (cochains X k).X p) (b : (cochains X k).X q) :
      values X k (p + q) (cupCochain X k p q a b) σ =
        values X k p a
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
        values X k q b
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) :=
    TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal X k p q (p + q) rfl a b σ
  rw [hc, hc, values_mapCochain, values_mapCochain, map_mul]
  rfl

/-- A nonzero mod-two cup square remains nonzero over any field of characteristic two. -/
theorem exists_singularCup_self_ne_zero_of_charTwo (X : TopCat.{0}) [CharP K 2]
    (h : ∃ a : X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1,
      X.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 1 2 rfl a a ≠ 0) :
    ∃ a : X.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 1,
      X.singularCup K (λ_ _).inv (λ_ _).hom 1 1 2 rfl a a ≠ 0 := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  let f := algebraMap (ZMod 2) K
  obtain ⟨g, hg⟩ := (Algebra.linearMap (ZMod 2) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective (ZMod 2) K))
  have hgf : Function.LeftInverse g.toAddMonoidHom f.toAddMonoidHom := fun t ↦
    LinearMap.congr_fun hg t
  obtain ⟨a, ha⟩ := h
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ 1 a
  rw [TopCat.singularCup_homologyπ] at ha
  let ω := (cochains X (ZMod 2)).iCycles 1 a
  have hω : (cochains X (ZMod 2)).d 1 2 ω = 0 :=
    ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 a
  let ω' := mapCochain X f.toAddMonoidHom 1 ω
  have hω' : (cochains X K).d 1 2 ω' = 0 := by
    change (cochains X K).d 1 2 (mapCochain X f.toAddMonoidHom 1 ω) = 0
    rw [← mapCochain_d, hω, mapCochain_zero]
  let a' := (cochains X K).moduleCatCyclesMk ω' 2 (CochainComplex.next ℕ 1) hω'
  refine ⟨(cochains X K).homologyπ 1 a', ?_⟩
  rw [TopCat.singularCup_homologyπ]
  intro hz
  obtain ⟨y, hy⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _
    (CochainComplex.prev_nat_succ 1) _).1 hz
  apply ha
  apply (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _
    (CochainComplex.prev_nat_succ 1) _).2
  refine ⟨mapCochain X g.toAddMonoidHom 1 y,
    HomologicalComplex.moduleCat_iCycles_injective _ 2 ?_⟩
  have hy' := (ChainComplex.linearYonedaObj_iCycles_toCycles_apply 1 2 y).symm.trans
    ((congrArg _ hy).trans (ChainComplex.iCycles_cupCycles _ _ 1 1 2 rfl a' a'))
  change (cochains X K).d 1 2 y =
     cupCochain X K 1 1 ((cochains X K).iCycles 1 a') ((cochains X K).iCycles 1 a') at hy'
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hy'
  change (cochains X K).d 1 2 y =
    cupCochain X K 1 1 (mapCochain X f.toAddMonoidHom 1 ω) (mapCochain X f.toAddMonoidHom 1 ω) at hy'
  rw [← mapCochain_cup] at hy'
  have hy'' := congrArg (mapCochain X g.toAddMonoidHom 2) hy'
  rw [mapCochain_d X _ 1, mapCochain_leftInverse X _ _ hgf] at hy''
  rw [ChainComplex.linearYonedaObj_iCycles_toCycles_apply, ChainComplex.iCycles_cupCycles]
  exact hy''

end JainFirst
