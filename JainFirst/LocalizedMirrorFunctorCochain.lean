module

public import JainFirst.LocalizedMirrorObjects
public import JainFirst.MatrixFactorizationDG
import all JainFirst.LocalizedMirrorObjects
import all JainFirst.MatrixFactorizationDG

/-!
# Cochains of the localized mirror functor

We fix a curved parity-graded A∞ category in characteristic two, an object `T` with
curvature `w e_T`, and a family of curvature-zero objects with finite free mixed cochains.
The localized mirror of each object is the matrix factorization of its mixed cochains.

A cochain between two such factorizations is the same as a linear map between the total
mixed cochain modules. We record this identification in both directions and check that it
takes composition of linear maps to DG composition (in path order), the commutator with the
mixed differentials to the DG differential, and the identity map to the DG identity.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti

namespace JainFirst.CurvedAInfinityCategory

universe u v

variable {R : Type v} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, v} R O}

/-- The algebraic inputs of the localized mirror construction for the objects indexed by `j`.

* `torus` is the source object `T` and `unit` is its chosen strict unit cochain `e_T`;
* the curvature of `T` is `potential • unit` and every object `j P` has zero curvature;
* `e_T` is a strict left unit on mixed cochains: `m₂(e_T, a) = a`, and every higher operation
  `m_{k+3}(e_T, a, x₁, …, x_{k+1})` with a mixed second input and curvature-zero objects
  vanishes;
* every homogeneous piece of the mixed cochains `CF(T, j P)` is finite free.

The curved Stasheff identities of the combined category are part of `C`. -/
structure LocalizedMirrorData (C : CurvedAInfinityCategory Q) {O' : Type u} (j : O' → O) where
  /-- The source object `T`. -/
  torus : O
  /-- The potential `w`. -/
  potential : R
  /-- The strict unit cochain `e_T`. -/
  unit : Q.hom torus torus
  /-- The curvature of `T` is `w e_T`. -/
  curvature_torus : C.m.curvature torus = potential • unit
  /-- The objects in the image have zero curvature. -/
  curvature_obj (P : O') : C.m.curvature (j P) = 0
  /-- The unit acts as the identity on mixed cochains. -/
  unit_comp (P : O') (a : Q.hom torus (j P)) : C.m.comp torus torus (j P) unit a = a
  /-- The unit is killed by the higher operations with a mixed second input. -/
  unit_higher (k : ℕ) (X : Fin (k + 2) → O') (a : Q.hom torus (j (X 0)))
    (x : ∀ i : Fin (k + 1), Q.hom (j (X i.castSucc)) (j (X i.succ))) :
    C.m.extend (Fin.cons torus (Fin.cons torus (j ∘ X)))
      (Fin.cons (Q.ι torus torus unit) (Fin.cons (Q.ι torus (j (X 0)) a)
        fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i))) = 0
  /-- The homogeneous mixed cochains are free. -/
  free (P : O') (p : ZMod 2) : Module.Free R (mixedPiece Q torus (j P) p)
  /-- The homogeneous mixed cochains are finitely generated. -/
  finite (P : O') (p : ZMod 2) : Module.Finite R (mixedPiece Q torus (j P) p)

namespace LocalizedMirrorData

variable {C : CurvedAInfinityCategory Q} {O' : Type u} {j : O' → O}
  (D : LocalizedMirrorData C j)

/-- The even-to-odd part of the mixed differential. -/
@[expose]
def mixedD₀ (P : O') : mixedPiece Q D.torus (j P) 0 →ₗ[R] mixedPiece Q D.torus (j P) 1 :=
  (C.m.differential D.torus (j P)).restrict fun a ha ↦ by
    simpa only [zero_add] using C.differential_mem_grade D.torus (j P) ha

/-- The odd-to-even part of the mixed differential. -/
@[expose]
def mixedD₁ (P : O') : mixedPiece Q D.torus (j P) 1 →ₗ[R] mixedPiece Q D.torus (j P) 0 :=
  (C.m.differential D.torus (j P)).restrict fun a ha ↦ by
    have h : (1 + 1 : ZMod 2) = 0 := by decide
    simpa only [h] using C.differential_mem_grade D.torus (j P) ha

/-- The localized mirror of an object: its mixed cochains as a matrix factorization.
This is `CurvedAInfinityCategory.mixedFactorization`, written out so that its components
are available definitionally. -/
@[expose]
def obj (P : O') : TauCeti.MatrixFactorization R D.potential :=
  letI := D.free P 0
  letI := D.free P 1
  letI := D.finite P 0
  letI := D.finite P 1
  ⟨{ X₀ := FGModuleCat.of R (mixedPiece Q D.torus (j P) 0)
     X₁ := FGModuleCat.of R (mixedPiece Q D.torus (j P) 1)
     d₀ := FGModuleCat.ofHom (D.mixedD₀ P)
     d₁ := FGModuleCat.ofHom (D.mixedD₁ P)
     d₀_comp_d₁ := by
       apply FGModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       apply Subtype.ext
       exact C.mixed_differential_square D.torus (j P) D.potential D.unit D.curvature_torus
         (D.curvature_obj P) (D.unit_comp P) a
     d₁_comp_d₀ := by
       apply FGModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       apply Subtype.ext
       exact C.mixed_differential_square D.torus (j P) D.potential D.unit D.curvature_torus
         (D.curvature_obj P) (D.unit_comp P) a },
    inferInstance, inferInstance⟩

/-- The DG cochains between the mirrors of two objects. -/
abbrev Cochains (P P' : O') :=
  CurvedDuplexDG.Cochains (MatrixFactorization.toModuleDuplex (R := R) (w := D.potential))
    (D.obj P) (D.obj P')

/-- A DG cochain between mirrors, as an element of the Hom module of the DG category. -/
def toHom (P P' : O') :
    D.Cochains P P' →ₗ[R] (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P') :=
  LinearMap.id

/-- An element of the Hom module of the DG category, as a DG cochain between mirrors. -/
def fromHom (P P' : O') :
    (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P') →ₗ[R] D.Cochains P P' :=
  LinearMap.id

@[simp]
theorem fromHom_toHom (P P' : O') (c : D.Cochains P P') : D.fromHom P P' (D.toHom P P' c) = c := by
  rfl

@[simp]
theorem toHom_fromHom (P P' : O')
    (c : (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P')) :
    D.toHom P P' (D.fromHom P P' c) = c := by
  rfl

/-- The mixed cochains of an object. -/
abbrev Mixed (P : O') := Q.hom D.torus (j P)

/-- The mixed differential on the cochains of an object. -/
abbrev mixedDifferential (P : O') : D.Mixed P →ₗ[R] D.Mixed P :=
  C.m.differential D.torus (j P)

/-- The projection of a mixed cochain onto one parity. -/
@[expose]
def proj (P : O') (p : ZMod 2) : D.Mixed P →ₗ[R] mixedPiece Q D.torus (j P) p :=
  DirectSum.component R (ZMod 2) (fun q ↦ (Q.grading D.torus (j P)).piece q) p ∘ₗ
    (DirectSum.decomposeLinearEquiv (Q.grading D.torus (j P)).piece).toLinearMap

/-- The inclusion of one parity into the mixed cochains. -/
abbrev incl (P : O') (p : ZMod 2) : mixedPiece Q D.torus (j P) p →ₗ[R] D.Mixed P :=
  ((Q.grading D.torus (j P)).piece p).subtype

theorem coe_proj (P : O') (p : ZMod 2) (a : D.Mixed P) :
    (D.proj P p a : D.Mixed P) =
      DirectSum.decompose (Q.grading D.torus (j P)).piece a p := by
  rfl


theorem proj_incl_self (P : O') (p : ZMod 2) (y : mixedPiece Q D.torus (j P) p) :
    D.proj P p (D.incl P p y) = y := by
  apply Subtype.ext
  rw [coe_proj]
  exact DirectSum.decompose_of_mem_same _ y.2

theorem proj_incl_ne (P : O') {p q : ZMod 2} (h : p ≠ q) (y : mixedPiece Q D.torus (j P) p) :
    D.proj P q (D.incl P p y) = 0 := by
  apply Subtype.ext
  rw [coe_proj]
  exact DirectSum.decompose_of_mem_ne _ y.2 h

theorem proj_zero_incl_one (P : O') (y : mixedPiece Q D.torus (j P) 1) :
    D.proj P 0 (D.incl P 1 y) = 0 :=
  D.proj_incl_ne P (by decide) y

theorem proj_one_incl_zero (P : O') (y : mixedPiece Q D.torus (j P) 0) :
    D.proj P 1 (D.incl P 0 y) = 0 :=
  D.proj_incl_ne P (by decide) y

/-- Every mixed cochain is the sum of its two homogeneous parts. -/
theorem incl_proj_add (P : O') (a : D.Mixed P) :
    D.incl P 0 (D.proj P 0 a) + D.incl P 1 (D.proj P 1 a) = a := by
  classical
  let ℳ := (Q.grading D.torus (j P)).piece
  have h := DirectSum.sum_support_decompose ℳ a
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
    rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero])] at h
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
  exact h

/-- A linear map between mixed cochain modules, regarded as a DG cochain between mirrors. -/
@[expose]
def cochainOf (P P' : O') : (D.Mixed P →ₗ[R] D.Mixed P') →ₗ[R] D.Cochains P P' where
  toFun φ :=
    ((ModuleCat.ofHom (D.proj P' 0 ∘ₗ φ ∘ₗ D.incl P 0),
        ModuleCat.ofHom (D.proj P' 1 ∘ₗ φ ∘ₗ D.incl P 1)),
      (ModuleCat.ofHom (D.proj P' 1 ∘ₗ φ ∘ₗ D.incl P 0),
        ModuleCat.ofHom (D.proj P' 0 ∘ₗ φ ∘ₗ D.incl P 1)))
  map_add' φ ψ := by
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    rfl
  map_smul' r φ := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul]
    rfl

/-- Evaluate a DG cochain between mirrors on a mixed cochain. -/
@[expose]
def evalCochain (P P' : O') : D.Cochains P P' →ₗ[R] D.Mixed P →ₗ[R] D.Mixed P' :=
  LinearMap.mk₂ R (fun c a ↦
      D.incl P' 0 (c.1.1.hom (D.proj P 0 a)) + D.incl P' 1 (c.1.2.hom (D.proj P 1 a)) +
        D.incl P' 1 (c.2.1.hom (D.proj P 0 a)) + D.incl P' 0 (c.2.2.hom (D.proj P 1 a)))
    (fun c c' a ↦ by simp only [Prod.fst_add, Prod.snd_add, ModuleCat.hom_add,
      LinearMap.add_apply, map_add]; abel)
    (fun r c a ↦ by simp only [Prod.smul_fst, Prod.smul_snd, ModuleCat.hom_smul,
      LinearMap.smul_apply, map_smul, smul_add])
    (fun c a a' ↦ by simp only [map_add]; abel)
    (fun r c a ↦ by simp only [map_smul, smul_add])

theorem evalCochain_apply (P P' : O') (c : D.Cochains P P') (a : D.Mixed P) :
    D.evalCochain P P' c a =
      D.incl P' 0 (c.1.1.hom (D.proj P 0 a)) + D.incl P' 1 (c.1.2.hom (D.proj P 1 a)) +
        D.incl P' 1 (c.2.1.hom (D.proj P 0 a)) + D.incl P' 0 (c.2.2.hom (D.proj P 1 a)) :=
  rfl

/-- Evaluating the cochain of a linear map recovers the map. -/
@[simp]
theorem evalCochain_cochainOf (P P' : O') (φ : D.Mixed P →ₗ[R] D.Mixed P') (a : D.Mixed P) :
    D.evalCochain P P' (D.cochainOf P P' φ) a = φ a := by
  rw [evalCochain_apply]
  change D.incl P' 0 (D.proj P' 0 (φ (D.incl P 0 (D.proj P 0 a)))) +
      D.incl P' 1 (D.proj P' 1 (φ (D.incl P 1 (D.proj P 1 a)))) +
      D.incl P' 1 (D.proj P' 1 (φ (D.incl P 0 (D.proj P 0 a)))) +
      D.incl P' 0 (D.proj P' 0 (φ (D.incl P 1 (D.proj P 1 a)))) = φ a
  conv_rhs => rw [← D.incl_proj_add P a, map_add, ← D.incl_proj_add P' (φ _),
    ← D.incl_proj_add P' (φ (D.incl P 1 _))]
  abel

theorem evalCochain_incl_zero (P P' : O') (c : D.Cochains P P')
    (y : mixedPiece Q D.torus (j P) 0) :
    D.evalCochain P P' c (D.incl P 0 y) =
      D.incl P' 0 (c.1.1.hom y) + D.incl P' 1 (c.2.1.hom y) := by
  rw [evalCochain_apply, proj_incl_self, proj_one_incl_zero]
  simp only [map_zero, add_zero]

theorem evalCochain_incl_one (P P' : O') (c : D.Cochains P P')
    (y : mixedPiece Q D.torus (j P) 1) :
    D.evalCochain P P' c (D.incl P 1 y) =
      D.incl P' 1 (c.1.2.hom y) + D.incl P' 0 (c.2.2.hom y) := by
  rw [evalCochain_apply, proj_incl_self, proj_zero_incl_one]
  simp only [map_zero, add_zero, zero_add]

/-- The cochain of the evaluation of a cochain is the cochain itself. -/
@[simp]
theorem cochainOf_evalCochain (P P' : O') (c : D.Cochains P P') :
    D.cochainOf P P' (D.evalCochain P P' c) = c := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  · change D.proj P' 0 (D.evalCochain P P' c (D.incl P 0 y)) = c.1.1.hom y
    rw [evalCochain_incl_zero, map_add, proj_incl_self, proj_zero_incl_one, add_zero]
  · change D.proj P' 1 (D.evalCochain P P' c (D.incl P 1 y)) = c.1.2.hom y
    rw [evalCochain_incl_one, map_add, proj_incl_self, proj_one_incl_zero, add_zero]
  · change D.proj P' 1 (D.evalCochain P P' c (D.incl P 0 y)) = c.2.1.hom y
    rw [evalCochain_incl_zero, map_add, proj_incl_self, proj_one_incl_zero, zero_add]
  · change D.proj P' 0 (D.evalCochain P P' c (D.incl P 1 y)) = c.2.2.hom y
    rw [evalCochain_incl_one, map_add, proj_incl_self, proj_zero_incl_one, zero_add]

/-- Cochains between mirrors are determined by their evaluations. -/
theorem evalCochain_injective (P P' : O') : Function.Injective (D.evalCochain P P') := by
  intro c c' h
  rw [← D.cochainOf_evalCochain P P' c, h, cochainOf_evalCochain]

/-- Two linear maps out of the mixed cochains agree if they agree on both parities. -/
theorem mixed_ext {M : Type*} [AddCommGroup M] [Module R M] (P : O') {f g : D.Mixed P →ₗ[R] M}
    (h₀ : ∀ y, f (D.incl P 0 y) = g (D.incl P 0 y))
    (h₁ : ∀ y, f (D.incl P 1 y) = g (D.incl P 1 y)) : f = g := by
  ext a
  rw [← D.incl_proj_add P a, map_add, map_add, h₀, h₁]

theorem mixedDifferential_incl_zero (P : O') (y : mixedPiece Q D.torus (j P) 0) :
    D.mixedDifferential P (D.incl P 0 y) = D.incl P 1 (D.mixedD₀ P y) :=
  rfl

theorem mixedDifferential_incl_one (P : O') (y : mixedPiece Q D.torus (j P) 1) :
    D.mixedDifferential P (D.incl P 1 y) = D.incl P 0 (D.mixedD₁ P y) :=
  rfl

@[simp]
theorem duplex_d₀ (P : O') :
    (MatrixFactorization.toModuleDuplex (D.obj P)).d₀.hom = D.mixedD₀ P :=
  rfl

@[simp]
theorem duplex_d₁ (P : O') :
    (MatrixFactorization.toModuleDuplex (D.obj P)).d₁.hom = D.mixedD₁ P :=
  rfl

private theorem sub_eq_add' {M : Type*} [AddCommGroup M] [Module R M] (a b : M) :
    a - b = a + b := by
  have h : -b = b := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]
  rw [sub_eq_add_neg, h]

/-- The DG differential of a cochain evaluates to the commutator with the mixed
differentials, which has no signs in characteristic two. -/
theorem evalCochain_differential (P P' : O') (c : D.Cochains P P') (a : D.Mixed P) :
    D.evalCochain P P'
        (CurvedDuplexDG.differential (MatrixFactorization.toModuleDuplex (R := R)
          (w := D.potential)) (D.obj P) (D.obj P') c) a =
      D.mixedDifferential P' (D.evalCochain P P' c a) +
        D.evalCochain P P' c (D.mixedDifferential P a) := by
  have h := D.mixed_ext P
    (f := D.evalCochain P P' (CurvedDuplexDG.differential (MatrixFactorization.toModuleDuplex
      (R := R) (w := D.potential)) (D.obj P) (D.obj P') c))
    (g := D.mixedDifferential P' ∘ₗ D.evalCochain P P' c +
      D.evalCochain P P' c ∘ₗ D.mixedDifferential P) ?_ ?_
  · exact LinearMap.congr_fun h a
  · intro y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, evalCochain_incl_zero,
      mixedDifferential_incl_zero, evalCochain_incl_one, map_add, mixedDifferential_incl_one,
      CurvedDuplexDG.differential_apply, CurvedDuplex.oddDifferential_apply,
      CurvedDuplex.evenDifferential_apply, ModuleCat.hom_add, ModuleCat.hom_sub,
      ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.comp_apply, duplex_d₀, duplex_d₁,
      map_sub]
    rw [sub_eq_add' (R := R)]
    generalize D.incl P' 0 = i0
    generalize D.incl P' 1 = i1
    generalize (ModuleCat.Hom.hom c.2.2) ((D.mixedD₀ P) y) = A1
    generalize (ModuleCat.Hom.hom c.1.2) ((D.mixedD₀ P) y) = A2
    generalize (D.mixedD₀ P') ((ModuleCat.Hom.hom c.1.1) y) = A3
    generalize (D.mixedD₁ P') ((ModuleCat.Hom.hom c.2.1) y) = A4
    abel
  · intro y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, evalCochain_incl_zero,
      mixedDifferential_incl_zero, evalCochain_incl_one, map_add, mixedDifferential_incl_one,
      CurvedDuplexDG.differential_apply, CurvedDuplex.oddDifferential_apply,
      CurvedDuplex.evenDifferential_apply, ModuleCat.hom_add, ModuleCat.hom_sub,
      ModuleCat.hom_comp, LinearMap.sub_apply, LinearMap.comp_apply, duplex_d₀, duplex_d₁,
      map_sub]
    rw [sub_eq_add' (R := R)]
    generalize D.incl P' 0 = i0
    generalize D.incl P' 1 = i1
    generalize (ModuleCat.Hom.hom c.2.1) ((D.mixedD₁ P) y) = A1
    generalize (ModuleCat.Hom.hom c.1.1) ((D.mixedD₁ P) y) = A2
    generalize (D.mixedD₀ P') ((ModuleCat.Hom.hom c.2.2) y) = A3
    generalize (D.mixedD₁ P') ((ModuleCat.Hom.hom c.1.2) y) = A4
    abel

/-- DG composition, in path order, evaluates to composition of linear maps. -/
theorem evalCochain_composition (P P' P'' : O') (c : D.Cochains P P') (c' : D.Cochains P' P'')
    (a : D.Mixed P) :
    D.evalCochain P P''
        (CurvedDuplexDG.composition (MatrixFactorization.toModuleDuplex (R := R)
          (w := D.potential)) (D.obj P) (D.obj P') (D.obj P'') c c') a =
      D.evalCochain P' P'' c' (D.evalCochain P P' c a) := by
  have h := D.mixed_ext P
    (f := D.evalCochain P P'' (CurvedDuplexDG.composition (MatrixFactorization.toModuleDuplex
      (R := R) (w := D.potential)) (D.obj P) (D.obj P') (D.obj P'') c c'))
    (g := D.evalCochain P' P'' c' ∘ₗ D.evalCochain P P' c) ?_ ?_
  · exact LinearMap.congr_fun h a
  · intro y
    simp only [LinearMap.comp_apply, evalCochain_incl_zero, evalCochain_incl_one, map_add,
      CurvedDuplexDG.composition_apply, Prod.fst_add, CurvedDuplex.compEvenEven_fst,
      CurvedDuplex.compEvenOdd_fst, CurvedDuplex.compOddEven_fst, CurvedDuplex.compOddOdd_fst,
      ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply]
    generalize D.incl P'' 0 = i0
    generalize D.incl P'' 1 = i1
    generalize (ModuleCat.Hom.hom c'.1.1) ((ModuleCat.Hom.hom c.1.1) y) = A1
    generalize (ModuleCat.Hom.hom c'.2.2) ((ModuleCat.Hom.hom c.2.1) y) = A2
    generalize (ModuleCat.Hom.hom c'.2.1) ((ModuleCat.Hom.hom c.1.1) y) = A3
    generalize (ModuleCat.Hom.hom c'.1.2) ((ModuleCat.Hom.hom c.2.1) y) = A4
    abel
  · intro y
    simp only [LinearMap.comp_apply, evalCochain_incl_zero, evalCochain_incl_one, map_add,
      CurvedDuplexDG.composition_apply, Prod.snd_add, CurvedDuplex.compEvenEven_snd,
      CurvedDuplex.compEvenOdd_snd, CurvedDuplex.compOddEven_snd, CurvedDuplex.compOddOdd_snd,
      ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply]
    generalize D.incl P'' 0 = i0
    generalize D.incl P'' 1 = i1
    generalize (ModuleCat.Hom.hom c'.1.2) ((ModuleCat.Hom.hom c.1.2) y) = A1
    generalize (ModuleCat.Hom.hom c'.2.1) ((ModuleCat.Hom.hom c.2.2) y) = A2
    generalize (ModuleCat.Hom.hom c'.2.2) ((ModuleCat.Hom.hom c.1.2) y) = A3
    generalize (ModuleCat.Hom.hom c'.1.1) ((ModuleCat.Hom.hom c.2.2) y) = A4
    abel

/-- The DG identity evaluates to the identity map. -/
theorem evalCochain_id (P : O') (a : D.Mixed P) :
    D.evalCochain P P (CurvedDuplex.idEven (MatrixFactorization.toModuleDuplex (R := R)
      (w := D.potential) (D.obj P)), 0) a = a := by
  rw [evalCochain_apply]
  simp only [CurvedDuplex.idEven_fst, CurvedDuplex.idEven_snd, ModuleCat.hom_id,
    LinearMap.id_apply, Prod.fst_zero, Prod.snd_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
    map_zero, add_zero]
  exact D.incl_proj_add P a

theorem proj_of_mem_ne (P : O') {p q : ZMod 2} {y : D.Mixed P}
    (hy : y ∈ (Q.grading D.torus (j P)).piece p) (h : p ≠ q) : D.proj P q y = 0 :=
  D.proj_incl_ne P h ⟨y, hy⟩

/-- A linear map shifting parity by `r` gives a cochain of parity `r`. -/
theorem cochainOf_mem (P P' : O') (r : ZMod 2) (φ : D.Mixed P →ₗ[R] D.Mixed P')
    (hφ : ∀ (q : ZMod 2) (y : D.Mixed P), y ∈ (Q.grading D.torus (j P)).piece q →
      φ y ∈ (Q.grading D.torus (j P')).piece (q + r)) :
    D.toHom P P' (D.cochainOf P P' φ) ∈
      ((MatrixFactorization.dgQuiver D.potential).grading (D.obj P) (D.obj P')).piece r := by
  have h0 (y : mixedPiece Q D.torus (j P) 0) := hφ 0 _ y.2
  have h1 (y : mixedPiece Q D.torus (j P) 1) := hφ 1 _ y.2
  rcases parity_cases r with rfl | rfl
  · change D.cochainOf P P' φ ∈ (pairGrading R _ _).piece 0
    rw [pairGrading_zero]
    refine Prod.ext (ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
      (ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
    · exact D.proj_of_mem_ne P' (h0 y) (by decide)
    · exact D.proj_of_mem_ne P' (h1 y) (by decide)
  · change D.cochainOf P P' φ ∈ (pairGrading R _ _).piece 1
    rw [pairGrading_one]
    refine Prod.ext (ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
      (ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
    · exact D.proj_of_mem_ne P' (h0 y) (by decide)
    · exact D.proj_of_mem_ne P' (h1 y) (by decide)

/-! ### The Hom modules of the matrix factorization DG category -/

/-- Evaluate an element of the DG Hom module on a mixed cochain. -/
def evalHom (P P' : O') :
    (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P') →ₗ[R]
      D.Mixed P →ₗ[R] D.Mixed P' :=
  D.evalCochain P P' ∘ₗ D.fromHom P P'

/-- The DG Hom element of a linear map between mixed cochain modules. -/
def homOf (P P' : O') :
    (D.Mixed P →ₗ[R] D.Mixed P') →ₗ[R]
      (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P') :=
  D.toHom P P' ∘ₗ D.cochainOf P P'

@[simp]
theorem evalHom_homOf (P P' : O') (φ : D.Mixed P →ₗ[R] D.Mixed P') (a : D.Mixed P) :
    D.evalHom P P' (D.homOf P P' φ) a = φ a :=
  D.evalCochain_cochainOf P P' φ a

/-- DG Hom elements between mirrors are determined by their evaluations. -/
theorem evalHom_injective (P P' : O') : Function.Injective (D.evalHom P P') := by
  intro c c' h
  have h' := D.evalCochain_injective P P' h
  rw [← D.toHom_fromHom P P' c, ← D.toHom_fromHom P P' c']
  exact congrArg (D.toHom P P') h'

/-- Two DG Hom elements with the same evaluation on every mixed cochain are equal. -/
theorem homExt {P P' : O'}
    {c c' : (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P')}
    (h : ∀ a, D.evalHom P P' c a = D.evalHom P P' c' a) : c = c' :=
  D.evalHom_injective P P' (LinearMap.ext h)

/-- A linear map shifting parity by `r` gives a DG Hom element of parity `r`. -/
theorem homOf_mem (P P' : O') (r : ZMod 2) (φ : D.Mixed P →ₗ[R] D.Mixed P')
    (hφ : ∀ (q : ZMod 2) (y : D.Mixed P), y ∈ (Q.grading D.torus (j P)).piece q →
      φ y ∈ (Q.grading D.torus (j P')).piece (q + r)) :
    D.homOf P P' φ ∈
      ((MatrixFactorization.dgQuiver D.potential).grading (D.obj P) (D.obj P')).piece r :=
  D.cochainOf_mem P P' r φ hφ

/-- The DG differential evaluates to the commutator with the mixed differentials. -/
theorem evalHom_d (P P' : O')
    (c : (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P')) (a : D.Mixed P) :
    D.evalHom P P' ((MatrixFactorization.dgCategory D.potential).d (D.obj P) (D.obj P') c) a =
      D.mixedDifferential P' (D.evalHom P P' c a) +
        D.evalHom P P' c (D.mixedDifferential P a) :=
  D.evalCochain_differential P P' (D.fromHom P P' c) a

/-- DG composition, in path order, evaluates to composition of linear maps. -/
theorem evalHom_comp (P P' P'' : O')
    (c : (MatrixFactorization.dgQuiver D.potential).hom (D.obj P) (D.obj P'))
    (c' : (MatrixFactorization.dgQuiver D.potential).hom (D.obj P') (D.obj P''))
    (a : D.Mixed P) :
    D.evalHom P P''
        ((MatrixFactorization.dgCategory D.potential).comp (D.obj P) (D.obj P') (D.obj P'') c c')
        a =
      D.evalHom P' P'' c' (D.evalHom P P' c a) :=
  D.evalCochain_composition P P' P'' (D.fromHom P P' c) (D.fromHom P' P'' c') a

/-- The DG identity evaluates to the identity. -/
theorem evalHom_id (P : O') (a : D.Mixed P) :
    D.evalHom P P ((MatrixFactorization.dgCategory D.potential).id (D.obj P)) a = a :=
  D.evalCochain_id P a

end LocalizedMirrorData

end JainFirst.CurvedAInfinityCategory
