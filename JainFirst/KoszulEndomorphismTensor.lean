module

public import JainFirst.MatrixFactorization
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic
public import Mathlib.RingTheory.Nakayama
import all JainFirst.MatrixFactorization
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic
import all TauCeti.Algebra.Homology.Curved.Duplex
import all TauCeti.Algebra.Homology.Curved.HomComplex
import all TauCeti.Algebra.Homology.Curved.Tensor

/-!
# Nonvanishing of endomorphism cohomology for factorizations with small differentials

Let `I` be an ideal contained in the Jacobson radical of `R`. Call a morphism `f` of an
`R`-linear category `I`-small if `f ∈ I • (A ⟶ B)`. If both differentials of a matrix
factorization `X` are `I`-small and the even component `X₀` is nonzero, then the class of the
identity in `H⁰(End X)` is nonzero: a null-homotopy `𝟙 = d h + h d` would make `𝟙_{X₀}`
`I`-small, hence `X₀ = I X₀`, hence `X₀ = 0` by Nakayama.

`I`-smallness is closed under composition with arbitrary maps, sums, whiskering and
`Biprod.ofComponents`, so it is preserved by the tensor product of matrix factorizations.
This is the input for the `N`-variable Koszul factorizations in
`JainFirst.KoszulEndomorphismTensorKoszul`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.KoszulEndomorphismTensor

universe u v w'

section Small

variable {R : Type w'} [CommRing R] (I : Ideal R)

theorem map_mem_smul_top {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (L : M →ₗ[R] N) {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    L x ∈ I • (⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]; exact add_mem hx hy

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- A morphism is `I`-small if it lies in `I • (A ⟶ B)`. -/
def Small {A B : C} (f : A ⟶ B) : Prop := f ∈ I • (⊤ : Submodule R (A ⟶ B))

variable {I}

theorem Small.comp_right {A B D : C} {f : A ⟶ B} (hf : Small I f) (g : B ⟶ D) :
    Small I (f ≫ g) :=
  map_mem_smul_top I (Linear.rightComp R A g) hf

theorem Small.comp_left {A B D : C} (g : D ⟶ A) {f : A ⟶ B} (hf : Small I f) :
    Small I (g ≫ f) :=
  map_mem_smul_top I (Linear.leftComp R B g) hf

theorem Small.add {A B : C} {f g : A ⟶ B} (hf : Small I f) (hg : Small I g) :
    Small I (f + g) := add_mem hf hg

theorem Small.neg {A B : C} {f : A ⟶ B} (hf : Small I f) : Small I (-f) := neg_mem hf

theorem Small.zero {A B : C} : Small I (0 : A ⟶ B) := zero_mem _

theorem small_smul {A B : C} {r : R} (hr : r ∈ I) (f : A ⟶ B) : Small I (r • f) :=
  Submodule.smul_mem_smul hr trivial

theorem Small.ofComponents [HasBinaryBiproducts C] {X₁ X₂ Y₁ Y₂ : C} {f₁₁ : X₁ ⟶ Y₁}
    {f₁₂ : X₁ ⟶ Y₂} {f₂₁ : X₂ ⟶ Y₁} {f₂₂ : X₂ ⟶ Y₂} (h₁₁ : Small I f₁₁) (h₁₂ : Small I f₁₂)
    (h₂₁ : Small I f₂₁) (h₂₂ : Small I f₂₂) :
    Small I (Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂) := by
  unfold Biprod.ofComponents
  refine Small.add (Small.add (Small.add ?_ ?_) ?_) ?_ <;>
    refine Small.comp_left _ (Small.comp_right ?_ _) <;> assumption

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Right whiskering as an `R`-linear map. -/
def whiskerRightLinear {A B : C} (Z : C) : (A ⟶ B) →ₗ[R] (A ⊗ Z ⟶ B ⊗ Z) where
  toFun f := f ▷ Z
  map_add' f g := MonoidalPreadditive.add_whiskerRight f g
  map_smul' r f := MonoidalLinear.smul_whiskerRight r f Z

/-- Left whiskering as an `R`-linear map. -/
def whiskerLeftLinear (Z : C) {A B : C} : (A ⟶ B) →ₗ[R] (Z ⊗ A ⟶ Z ⊗ B) where
  toFun f := Z ◁ f
  map_add' f g := MonoidalPreadditive.whiskerLeft_add f g
  map_smul' r f := MonoidalLinear.whiskerLeft_smul Z r f

theorem Small.whiskerRight {A B : C} {f : A ⟶ B} (hf : Small I f) (Z : C) :
    Small I (f ▷ Z) :=
  map_mem_smul_top I (whiskerRightLinear (R := R) Z) hf

theorem Small.whiskerLeft (Z : C) {A B : C} {f : A ⟶ B} (hf : Small I f) :
    Small I (Z ◁ f) :=
  map_mem_smul_top I (whiskerLeftLinear (R := R) Z) hf

variable [HasBinaryBiproducts C] {v w : R}

theorem small_tensorD₀ {X : CurvedDuplex C v} {Y : CurvedDuplex C w}
    (hX₀ : Small I X.d₀) (hX₁ : Small I X.d₁) (hY₀ : Small I Y.d₀) (hY₁ : Small I Y.d₁) :
    Small I (CurvedDuplex.tensorD₀ X Y) :=
  Small.ofComponents (hX₀.whiskerRight _) (hY₀.whiskerLeft _) (hY₁.whiskerLeft _).neg
    (hX₁.whiskerRight _)

theorem small_tensorD₁ {X : CurvedDuplex C v} {Y : CurvedDuplex C w}
    (hX₀ : Small I X.d₀) (hX₁ : Small I X.d₁) (hY₀ : Small I Y.d₀) (hY₁ : Small I Y.d₁) :
    Small I (CurvedDuplex.tensorD₁ X Y) :=
  Small.ofComponents (hX₁.whiskerRight _) (hY₀.whiskerLeft _).neg (hY₁.whiskerLeft _)
    (hX₀.whiskerRight _)

end Monoidal

end Small

section Nakayama

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- Forgetting finite generation is `R`-linear on Hom modules. -/
def fgHomLinear (A B : FGModuleCat.{u} R) : (A ⟶ B) →ₗ[R] (A.obj ⟶ B.obj) where
  toFun f := f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Small.fgHom {A B : FGModuleCat.{u} R} {f : A ⟶ B} (hf : Small I f) :
    Small I f.hom :=
  map_mem_smul_top I (fgHomLinear A B) hf

/-- Evaluation at a point, as an `R`-linear map on endomorphisms. -/
def evalAt (M : ModuleCat.{u} R) (x : M) : (M ⟶ M) →ₗ[R] M where
  toFun f := f.hom x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Nakayama.** A finitely generated module whose identity is `I`-small, for `I` inside the
Jacobson radical, is zero. -/
theorem subsingleton_of_small_id (hI : I ≤ Ideal.jacobson ⊥) (M : ModuleCat.{u} R)
    [Module.Finite R M] (h : Small I (𝟙 M)) : Subsingleton M := by
  have hle : (⊤ : Submodule R M) ≤ I • ⊤ := fun x _ ↦ map_mem_smul_top I (evalAt M x) h
  rw [Ideal.jacobson_bot] at hI
  have htop := Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ (Module.Finite.fg_top) hle hI
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx : x ∈ (⊤ : Submodule R M) := trivial
  rw [htop] at hx
  exact (Submodule.mem_bot R).mp hx

end Nakayama

section EndCohomology

open JainFirst.MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

local notation "S" => ComplexShape.up (ZMod 2)

theorem prev_zero : (S).prev (0 : ZMod 2) = 1 :=
  (S).prev_eq' (show (S).Rel 1 0 by decide)

theorem next_zero : (S).next (0 : ZMod 2) = 1 :=
  (S).next_eq' (show (S).Rel 0 1 by decide)

theorem prev_one : (S).prev (1 : ZMod 2) = 0 :=
  (S).prev_eq' (show (S).Rel 0 1 by decide)

theorem next_one : (S).next (1 : ZMod 2) = 0 :=
  (S).next_eq' (show (S).Rel 1 0 by decide)

variable (X : TauCeti.MatrixFactorization R w)

/-- The short complex `odd → even → odd` computing even endomorphism cohomology. -/
abbrev evenShort := (periodicHom X X).sc' (1 : ZMod 2) 0 1

/-- The short complex `even → odd → even` computing odd endomorphism cohomology. -/
abbrev oddShort := (periodicHom X X).sc' (0 : ZMod 2) 1 0

local notation "D" => JainFirst.MatrixFactorization.toModuleDuplex X

theorem evenShort_g (f : (D).EvenCochain D) :
    (evenShort X).g.hom f = (D).evenDifferential D f := rfl

theorem evenShort_f (g : (D).OddCochain D) :
    (evenShort X).f.hom g = (D).oddDifferential D g := rfl

theorem oddShort_g (g : (D).OddCochain D) :
    (oddShort X).g.hom g = (D).oddDifferential D g := rfl

theorem oddShort_f (f : (D).EvenCochain D) :
    (oddShort X).f.hom f = (D).evenDifferential D f := rfl

/-- `H⁰(End X)` as cocycles modulo coboundaries. -/
def evenHomologyEquiv :
    (periodicHom X X).homology 0 ≃ₗ[R]
      (LinearMap.ker (evenShort X).g.hom ⧸ LinearMap.range (evenShort X).moduleCatToCycles) :=
  ((periodicHom X X).homologyIsoSc' 1 0 1 prev_zero next_zero ≪≫
      (evenShort X).moduleCatHomologyIso).toLinearEquiv

/-- `H¹(End X)` as cocycles modulo coboundaries. -/
def oddHomologyEquiv :
    (periodicHom X X).homology 1 ≃ₗ[R]
      (LinearMap.ker (oddShort X).g.hom ⧸ LinearMap.range (oddShort X).moduleCatToCycles) :=
  ((periodicHom X X).homologyIsoSc' 0 1 0 prev_one next_one ≪≫
      (oddShort X).moduleCatHomologyIso).toLinearEquiv

/-- The cohomology class of an even cocycle. -/
def evenClass (z : LinearMap.ker (evenShort X).g.hom) : (periodicHom X X).homology 0 :=
  (evenHomologyEquiv X).symm (Submodule.Quotient.mk z)

/-- The cohomology class of an odd cocycle. -/
def oddClass (z : LinearMap.ker (oddShort X).g.hom) : (periodicHom X X).homology 1 :=
  (oddHomologyEquiv X).symm (Submodule.Quotient.mk z)

theorem evenClass_eq_zero_iff (z : LinearMap.ker (evenShort X).g.hom) :
    evenClass X z = 0 ↔ ∃ g : (D).OddCochain D, (D).oddDifferential D g = z.1 := by
  rw [evenClass, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩

theorem oddClass_eq_zero_iff (z : LinearMap.ker (oddShort X).g.hom) :
    oddClass X z = 0 ↔ ∃ f : (D).EvenCochain D, (D).evenDifferential D f = z.1 := by
  rw [oddClass, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩

theorem id_mem_evenCocycles :
    ((𝟙 (D).X₀, 𝟙 (D).X₁) : (D).EvenCochain D) ∈ LinearMap.ker (evenShort X).g.hom := by
  rw [LinearMap.mem_ker]
  change (D).evenDifferential D (𝟙 _, 𝟙 _) = 0
  rw [CurvedDuplex.evenDifferential_apply]
  simp

/-- The identity endomorphism as an even cocycle. -/
def idCocycle : LinearMap.ker (evenShort X).g.hom := ⟨_, id_mem_evenCocycles X⟩

/-- The unit class `[id] ∈ H⁰(End X)`. -/
def unitClass : (periodicHom X X).homology 0 := evenClass X (idCocycle X)

variable {X} {I : Ideal R}

/-- **The unit class is nonzero.** If both differentials are `I`-small for an ideal `I` in the
Jacobson radical and `X₀ ≠ 0`, then `[id] ≠ 0` in `H⁰(End X)`. -/
theorem unitClass_ne_zero (hI : I ≤ Ideal.jacobson ⊥) (h₀ : Small I X.obj.d₀)
    (h₁ : Small I X.obj.d₁) (hX : Nontrivial X.obj.X₀) : unitClass X ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := (evenClass_eq_zero_iff X _).mp h
  have hfst : (D).d₀ ≫ g.2 + g.1 ≫ (D).d₁ = 𝟙 X.obj.X₀.obj := by
    have := congrArg Prod.fst hg
    rw [CurvedDuplex.oddDifferential_apply] at this
    exact this
  have hsmall : Small I (𝟙 X.obj.X₀.obj) := by
    have : Small I ((D).d₀ ≫ g.2 + g.1 ≫ (D).d₁) :=
      Small.add (Small.comp_right h₀.fgHom _) (Small.comp_left _ h₁.fgHom)
    rw [hfst] at this
    exact this
  have := subsingleton_of_small_id hI X.obj.X₀.obj hsmall
  exact not_subsingleton X.obj.X₀ this

/-- **Nontriviality of `H⁰(End X)`** for factorizations with small differentials. -/
theorem nontrivial_evenEndHomology_of_small (hI : I ≤ Ideal.jacobson ⊥)
    (h₀ : Small I X.obj.d₀) (h₁ : Small I X.obj.d₁) (hX : Nontrivial X.obj.X₀) :
    Nontrivial ((periodicHom X X).homology 0) :=
  ⟨⟨unitClass X, 0, unitClass_ne_zero hI h₀ h₁ hX⟩⟩

end EndCohomology

end JainFirst.KoszulEndomorphismTensor
