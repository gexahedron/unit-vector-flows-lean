module

public import JainFirst.Floer.V4.CountFunctor
public import JainFirst.Unconditional.Torus.EvaluationCriterion
public import JainFirst.Unconditional.Torus.KoszulDuplexEvaluation
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory
import all JainFirst.ParityAInfinityFunctor

/-!
# M4.0: the torus component of an own-count functor is the pinned triangle-count map

For an own-count functor `F` (`V3.OwnCountComponents`), the unary component at an object `X`,
transported along `hobj X : F.obj X = ownMixedObjects X`, is the cochain map
`pinnedTorusMap X` whose four parity blocks are the weighted triangle counts
`mixedPolygonCoefficient … ![X, X] x a z` (mixed input `a`, source input `x`, output `z`).
It does not depend on `F` (`castHom_comp_first`).

Consequently (`cohomologyMap_bijective_of_evaluation`, M4.0 + M4.1) the endpoint obligation
`Bijective (F.cohomologyMap X X)` follows, for every own-count `F`, from three statements about
counts only: an evaluation `Ψ` on the target Hom complex killing its differential, `Ψ ∘ pinned`
bijective, and "cocycles killed by `Ψ` are coboundaries". With the Koszul evaluation of
`JainFirst.Unconditional.Torus.KoszulDuplexEvaluation` the last two inputs reduce to step (1)
(`CarriesKoszul`, regularity of `t`) and steps (3)–(4) (`Ψ ∘ pinned` bijective):
`cohomologyMap_bijective_of_koszul`.

This is an intermediate result: the hypotheses `CarriesKoszul`, `hreg` and the bijectivity of
`Ψ ∘ pinnedTorusMap X` remain to be proved for the selected geometry.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Torus

open JainFirst.Floer JainFirst.Floer.V3

set_option autoImplicit false

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [fG : ∀ X Y, Fintype (D.Generators X Y)]
  (fR : PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare D fR w T (j X) potential)

section Cast

/-- Transport of a Hom module of the matrix-factorization DG category along an equality of
objects. -/
def castHom {A B : TauCeti.MatrixFactorization R potential} (e : A = B) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom A A ≃ₗ[k]
      ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom B B := by
  subst e
  exact LinearEquiv.refl k _

omit [CharP k 2] [CharP R 2] in
theorem castHom_heq {A B : TauCeti.MatrixFactorization R potential} (e : A = B)
    (y : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom A A) :
    HEq (castHom (k := k) potential e y) y := by
  subst e
  rfl

theorem castHom_comp_differential {A B : TauCeti.MatrixFactorization R potential} (e : A = B) :
    (castHom (k := k) potential e).toLinearMap ∘ₗ
        (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          A A =
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          B B ∘ₗ (castHom (k := k) potential e).toLinearMap := by
  subst e
  rfl

end Cast

/-- The single chord `x` as a unary input path from `X` to `X`. -/
def unaryPath (X : P) (x : D.Generators (j X) (j X)) :
    ∀ i : Fin 1, D.Generators (j ((![X, X] : Fin 2 → P) i.castSucc))
      (j ((![X, X] : Fin 2 → P) i.succ)) :=
  Fin.snoc (α := fun i : Fin 1 ↦ D.Generators (j ((![X, X] : Fin 2 → P) i.castSucc))
    (j ((![X, X] : Fin 2 → P) i.succ))) (fun i ↦ i.elim0) x

/-- One parity block of the pinned unary cochain: the triangle counts with mixed input `a`,
source input `x` and output `z`. -/
def pinnedBlock (X : P) (x : D.Generators (j X) (j X)) (p q : ZMod 2) :
    (MixedGenerator D T (j X) p →₀ R) →ₗ[R] (MixedGenerator D T (j X) q →₀ R) := by
  classical
  exact Finsupp.linearCombination R fun a ↦
    ∑ z : MixedGenerator D T (j X) q,
      mixedPolygonCoefficient D fR w T j ![X, X] (unaryPath D j X x) a.val z.val •
        Finsupp.single z 1

theorem pinnedBlock_single (X : P) (x : D.Generators (j X) (j X)) (p q : ZMod 2)
    (a : MixedGenerator D T (j X) p) (z : MixedGenerator D T (j X) q) :
    pinnedBlock D fR w T j X x p q (Finsupp.single a 1) z =
      mixedPolygonCoefficient D fR w T j ![X, X] (unaryPath D j X x) a.val z.val := by
  classical
  rw [pinnedBlock, Finsupp.linearCombination_single, one_smul, Finset.sum_apply']
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- The pinned unary cochain of one chord `x`. -/
def pinnedCochain (X : P) (x : D.Generators (j X) (j X)) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects D fR w T j potential hsquare X)
      (ownMixedObjects D fR w T j potential hsquare X) :=
  ((ModuleCat.ofHom (pinnedBlock D fR w T j X x 0 0),
      ModuleCat.ofHom (pinnedBlock D fR w T j X x 1 1)),
    (ModuleCat.ofHom (pinnedBlock D fR w T j X x 0 1),
      ModuleCat.ofHom (pinnedBlock D fR w T j X x 1 0)))

/-- **The pinned torus map**: the unary cochain map defined by the triangle counts alone. -/
def pinnedTorusMap (X : P) :
    (sourceQuiver D k j).hom X X →ₗ[k]
      ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
        (ownMixedObjects D fR w T j potential hsquare X)
        (ownMixedObjects D fR w T j potential hsquare X) :=
  Finsupp.linearCombination k (pinnedCochain D fR (k := k) w T j potential hsquare X)

section Functor

variable (C : AInfinityCategory (sourceQuiver D k j))
  (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity)
  (hobj : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)

omit fG in
theorem first_single_eq (X : P) (x : D.Generators (j X) (j X)) :
    F.component.first X X (Finsupp.single x 1) =
      F.component 1 ![X, X] (fun i ↦ Finsupp.single (unaryPath D j X x i) 1) := by
  refine (MultilinearMap.curryRight_apply (F.component 1 ![X, X]) (fun i ↦ i.elim0)
    (Finsupp.single x 1)).trans (congrArg _ ?_)
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

theorem ownCountCochain_heq {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) :
    HEq (ownCountCochain D fR w T j potential hsquare C F hobj X x)
      (F.component n X (fun i ↦ Finsupp.single (x i) 1)) := by
  unfold ownCountCochain
  simp only [eq_mp_eq_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- **M4.0, chord level.** The transported unary component on a chord `x` is the pinned
triangle-count cochain of `x`. -/
theorem castHom_first_single
    (hown : OwnCountComponents D fR w T j potential hsquare C F hobj)
    (X : P) (x : D.Generators (j X) (j X)) :
    castHom potential (hobj X) (F.component.first X X (Finsupp.single x 1)) =
      pinnedCochain D fR (k := k) w T j potential hsquare X x := by
  have hc : castHom potential (hobj X) (F.component.first X X (Finsupp.single x 1)) =
      ownCountCochain D fR w T j potential hsquare C F hobj ![X, X] (unaryPath D j X x) := by
    apply eq_of_heq
    refine (castHom_heq potential (hobj X) _).trans ?_
    refine HEq.trans ?_ (ownCountCochain_heq D fR w T j potential hsquare C F hobj _ _).symm
    rw [first_single_eq]
  obtain ⟨h00, h11, h01, h10⟩ := hown 1 Nat.one_pos ![X, X] (unaryPath D j X x)
  rw [hc]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (Finsupp.ext fun z ↦ ?_))
  · exact (h00 a z).trans (pinnedBlock_single D fR w T j X x 0 0 a z).symm
  · exact (h11 a z).trans (pinnedBlock_single D fR w T j X x 1 1 a z).symm
  · exact (h01 a z).trans (pinnedBlock_single D fR w T j X x 0 1 a z).symm
  · exact (h10 a z).trans (pinnedBlock_single D fR w T j X x 1 0 a z).symm

/-- **M4.0.** For every own-count functor, the unary component at `X`, transported along
`hobj X`, is the pinned triangle-count map; in particular it does not depend on `F`. -/
theorem castHom_comp_first
    (hown : OwnCountComponents D fR w T j potential hsquare C F hobj) (X : P) :
    (castHom potential (hobj X)).toLinearMap ∘ₗ F.component.first X X =
      pinnedTorusMap D fR (k := k) w T j potential hsquare X := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  refine (castHom_first_single D fR w T j potential hsquare C F hobj hown X x).trans ?_
  change _ = Finsupp.linearCombination k (pinnedCochain D fR (k := k) w T j potential hsquare X)
    (Finsupp.single x 1)
  rw [Finsupp.linearCombination_single, one_smul]

/-- The pinned map is a chain map (inherited from any own-count functor). -/
theorem pinnedTorusMap_chain
    (hown : OwnCountComponents D fR w T j potential hsquare C F hobj) (X : P) :
    pinnedTorusMap D fR (k := k) w T j potential hsquare X ∘ₗ C.m.differential X X =
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          (ownMixedObjects D fR w T j potential hsquare X)
          (ownMixedObjects D fR w T j potential hsquare X) ∘ₗ
        pinnedTorusMap D fR (k := k) w T j potential hsquare X := by
  rw [← castHom_comp_first D fR w T j potential hsquare C F hobj hown, LinearMap.comp_assoc,
    show F.component.first X X ∘ₗ C.m.differential X X =
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
        (F.obj X) (F.obj X) ∘ₗ F.component.first X X from LinearMap.ext (F.chain X X),
    ← LinearMap.comp_assoc, castHom_comp_differential, LinearMap.comp_assoc]

omit [CharP k 2] in
theorem homologyMap_congr {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] {dA : A →ₗ[k] A} {dB : B →ₗ[k] B} (hA : dA ∘ₗ dA = 0) (hB : dB ∘ₗ dB = 0)
    {f g : A →ₗ[k] B} (hfg : f = g) (hf : f ∘ₗ dA = dB ∘ₗ f) (hg : g ∘ₗ dA = dB ∘ₗ g) :
    LinearMap.homologyMap f hA hB hf = LinearMap.homologyMap g hA hB hg := by
  subst hfg
  rfl

/-- **M4.0, cohomology.** For every own-count functor, bijectivity of the torus cohomology map
is bijectivity of the map induced by the pinned triangle counts. -/
theorem cohomologyMap_bijective_iff_pinned
    (hown : OwnCountComponents D fR w T j potential hsquare C F hobj) (X : P)
    (hchain : pinnedTorusMap D fR (k := k) w T j potential hsquare X ∘ₗ C.m.differential X X =
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          (ownMixedObjects D fR w T j potential hsquare X)
          (ownMixedObjects D fR w T j potential hsquare X) ∘ₗ
        pinnedTorusMap D fR (k := k) w T j potential hsquare X) :
    Function.Bijective (F.cohomologyMap X X) ↔
      Function.Bijective (LinearMap.homologyMap
        (pinnedTorusMap D fR (k := k) w T j potential hsquare X) (C.differential_sq X X)
        ((MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.differential_sq
          _ _) hchain) := by
  set e := castHom (k := k) potential (hobj X)
  have he := castHom_comp_differential (k := k) potential (hobj X)
  have hE1 := (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.differential_sq
    (F.obj X) (F.obj X)
  have hE2 := (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.differential_sq
    (ownMixedObjects D fR w T j potential hsquare X) (ownMixedObjects D fR w T j potential hsquare X)
  have hcomp := comp_chain (F.component.first X X) e.toLinearMap (LinearMap.ext (F.chain X X)) he
  rw [homologyMap_congr (C.differential_sq X X) _
    (castHom_comp_first D fR w T j potential hsquare C F hobj hown X).symm hchain hcomp]
  have hfun : ⇑(LinearMap.homologyMap (e.toLinearMap ∘ₗ F.component.first X X)
      (C.differential_sq X X) hE2 hcomp) =
      ⇑(LinearMap.homologyMap e.toLinearMap hE1 hE2 he) ∘ ⇑(F.cohomologyMap X X) := by
    funext c
    exact (LinearMap.homologyMap_homologyMap e.toLinearMap (F.component.first X X)
      (C.differential_sq X X) hE1 hE2 (LinearMap.ext (F.chain X X)) he c).symm
  have hbe : Function.Bijective (LinearMap.homologyMap e.toLinearMap hE1 hE2 he) := by
    have hcoe : ⇑(LinearMap.homologyMap e.toLinearMap hE1 hE2 he) =
        ⇑(e.homologyEquiv hE1 hE2 he) := by
      funext c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [LinearMap.homologyMap_mk, LinearEquiv.homologyEquiv_mk]
      rfl
    rw [hcoe]
    exact (e.homologyEquiv hE1 hE2 he).bijective
  rw [hfun]
  exact (Function.Bijective.of_comp_iff' hbe _).symm

/-- **M4.0 + M4.1: an `F`-independent criterion for endpoint obligation M7.** If an evaluation
`Ψ` of the target Hom complex kills its differential, `Ψ ∘ pinnedTorusMap X` is bijective, and
cocycles killed by `Ψ` are coboundaries, then `F.cohomologyMap X X` is bijective for every
own-count functor `F`. -/
theorem cohomologyMap_bijective_of_evaluation
    (hown : OwnCountComponents D fR w T j potential hsquare C F hobj) (X : P)
    {B : Type*} [AddCommGroup B] [Module k B]
    (Ψ : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects D fR w T j potential hsquare X)
      (ownMixedObjects D fR w T j potential hsquare X) →ₗ[k] B)
    (hΨ : Ψ ∘ₗ (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          (ownMixedObjects D fR w T j potential hsquare X)
          (ownMixedObjects D fR w T j potential hsquare X) = 0)
    (hbij : Function.Bijective (Ψ ∘ₗ pinnedTorusMap D fR (k := k) w T j potential hsquare X))
    (hker : ∀ e ∈ LinearMap.ker
        ((MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          (ownMixedObjects D fR w T j potential hsquare X)
          (ownMixedObjects D fR w T j potential hsquare X)), Ψ e = 0 →
        e ∈ LinearMap.range
          ((MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
            (ownMixedObjects D fR w T j potential hsquare X)
            (ownMixedObjects D fR w T j potential hsquare X))) :
    Function.Bijective (F.cohomologyMap X X) := by
  have hchain := pinnedTorusMap_chain D fR w T j potential hsquare C F hobj hown X
  rw [cohomologyMap_bijective_iff_pinned D fR w T j potential hsquare C F hobj hown X hchain]
  have hΨ' : Ψ ∘ₗ (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
        (ownMixedObjects D fR w T j potential hsquare X)
        (ownMixedObjects D fR w T j potential hsquare X) = (0 : B →ₗ[k] B) ∘ₗ Ψ := by
    rw [hΨ, LinearMap.zero_comp]
  exact homologyMap_bijective_of_evaluation (hA := C.differential_sq X X)
    (hE := (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.differential_sq
      _ _) (Φ := pinnedTorusMap D fR (k := k) w T j potential hsquare X)
    (Ψ := Ψ) (hΦ := hchain) (hΨ := hΨ') (hB0 := rfl) (hbij := hbij) (hker := hker)

section Koszul

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Elements of the restricted Hom module are cochains of the duplexes (identity map). -/
def restrictedToCochains (A : TauCeti.MatrixFactorization R potential) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom A A ≃
      CurvedDuplexDG.Cochains (MatrixFactorization.toModuleDuplex (R := R) (w := potential)) A A :=
  Equiv.refl _

/-- The differential of the restricted matrix-factorization DG category is the Hom
differential of the curved duplexes. -/
theorem mfDifferential_apply (A : TauCeti.MatrixFactorization R potential)
    (c : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom A A) :
    restrictedToCochains potential (k := k) A
        ((MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity.m.differential
          A A c) =
      CurvedDuplexDG.differential (MatrixFactorization.toModuleDuplex (R := R) (w := potential))
        A A (restrictedToCochains potential (k := k) A c) := by
  rw [ParityDGCategory.toAInfinity_differential]
  rfl

/-- The even-corner Koszul evaluation (`cochainEval`) as a map of `k`-modules. -/
def koszulEvalOver (A : TauCeti.MatrixFactorization R potential)
    (eV : ((MatrixFactorization.toModuleDuplex (R := R) (w := potential) A).X₀ ×
      (MatrixFactorization.toModuleDuplex (R := R) (w := potential) A).X₁) ≃ₗ[R]
        ((ι → Bool) → R))
    (I : Ideal R) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom A A →ₗ[k]
      (ModuleCat.restrictScalars (algebraMap k R)).obj (ModuleCat.of R ((ι → Bool) → R ⧸ I)) :=
  ((ModuleCat.restrictScalars (algebraMap k R)).map
    (ModuleCat.ofHom (cochainEval (MatrixFactorization.toModuleDuplex (R := R) (w := potential) A)
      eV I))).hom

omit [CharP k 2] [CharP R 2] in
theorem koszulEvalOver_apply (A : TauCeti.MatrixFactorization R potential)
    (eV : ((MatrixFactorization.toModuleDuplex (R := R) (w := potential) A).X₀ ×
      (MatrixFactorization.toModuleDuplex (R := R) (w := potential) A).X₁) ≃ₗ[R]
        ((ι → Bool) → R))
    (I : Ideal R) (c : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom A A) :
    (koszulEvalOver potential (k := k) A eV I c : (ι → Bool) → R ⧸ I) =
      cochainEval (MatrixFactorization.toModuleDuplex (R := R) (w := potential) A) eV I
        (restrictedToCochains potential (k := k) A c) := by
  unfold koszulEvalOver restrictedToCochains
  rfl

/-- **M7 reduced to steps (1), (3), (4) of the route.** Let `eV` identify the mixed
factorization `ownMixedObjects X` with the factorwise Koszul model (`CarriesKoszul`, step (1)),
with `t` a regular sequence. If the Koszul evaluation composed with the pinned triangle-count map
is bijective (steps (3) and (4)), then for every own-count functor `F` the torus cohomology map
`F.cohomologyMap X X` is bijective. -/
theorem cohomologyMap_bijective_of_koszul
    (hown : OwnCountComponents D fR w T j potential hsquare C F hobj) (X : P)
    (eV : ((MatrixFactorization.toModuleDuplex (R := R) (w := potential)
        (ownMixedObjects D fR w T j potential hsquare X)).X₀ ×
      (MatrixFactorization.toModuleDuplex (R := R) (w := potential)
        (ownMixedObjects D fR w T j potential hsquare X)).X₁) ≃ₗ[R] ((ι → Bool) → R))
    {t u : ι → R} {u' : ι → Rˣ}
    (hδ : CarriesKoszul (MatrixFactorization.toModuleDuplex (R := R) (w := potential))
      (ownMixedObjects D fR w T j potential hsquare X) eV t u u')
    (hreg : ∀ (V : Finset ι) (m : ι), m ∉ V → ∀ s : R, t m * s ∈ Koszul.spanOf t V →
      s ∈ Koszul.spanOf t V)
    (hbij : Function.Bijective
      (koszulEvalOver potential (k := k) (ownMixedObjects D fR w T j potential hsquare X) eV
        (Ideal.span (Set.range t)) ∘ₗ pinnedTorusMap D fR (k := k) w T j potential hsquare X)) :
    Function.Bijective (F.cohomologyMap X X) := by
  refine cohomologyMap_bijective_of_evaluation D fR w T j potential hsquare C F hobj hown X
    (koszulEvalOver potential (k := k) (ownMixedObjects D fR w T j potential hsquare X) eV
      (Ideal.span (Set.range t))) ?_ hbij ?_
  · refine LinearMap.ext fun c ↦ ?_
    have h := LinearMap.congr_fun (cochainEval_comp_differential hδ) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ParityDGCategory.toAInfinity_differential]
    exact h
  · intro e he hev
    rw [LinearMap.mem_ker, ParityDGCategory.toAInfinity_differential] at he
    obtain ⟨c, hc⟩ := cochainEval_ker hδ hreg e he hev
    refine ⟨c, ?_⟩
    rw [ParityDGCategory.toAInfinity_differential]
    exact hc

end Koszul

end Functor

end JainFirst.Unconditional.Torus
