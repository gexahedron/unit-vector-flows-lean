module

public import JainFirst.KoszulEndomorphismTensorKoszul
import all JainFirst.MatrixFactorization
import all JainFirst.KoszulEndomorphism
import all JainFirst.KoszulEndomorphismTensor
import all JainFirst.KoszulEndomorphismTensorClifford
import all JainFirst.KoszulEndomorphismTensorKoszul
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic
import all TauCeti.Algebra.Homology.Curved.Duplex
import all TauCeti.Algebra.Homology.Curved.HomComplex
import all TauCeti.Algebra.Homology.Curved.Tensor

/-!
# Odd endomorphism cohomology of the `N`-variable Koszul factorization

The odd generators `eᵢ` of `End K` (see `JainFirst.KoszulEndomorphismTensorKoszul`) are
cocycles of the two-periodic Hom complex `periodicHom K K`, and each class `[eᵢ] ∈ H¹(End K)`
is nonzero when the `aⱼ` lie in an ideal inside the Jacobson radical. The reason: the
component `X₀ → X₁` of `eᵢ` contains an identity block on a nonzero summand, while every odd
coboundary has `I`-small components.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti
open TauCeti.CurvedDuplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.KoszulEndomorphismTensor

universe u

variable {R : Type u} [CommRing R]

section Block

/-- `f` contains an identity block on a nonzero finitely generated module. -/
def HasUnitBlock {A B : FGModuleCat.{u} R} (f : A ⟶ B) : Prop :=
  ∃ (M : FGModuleCat.{u} R) (_ : Nontrivial M) (i : M ⟶ A) (q : B ⟶ M), i ≫ f ≫ q = 𝟙 M

theorem hasUnitBlock_id (M : FGModuleCat.{u} R) [Nontrivial M] : HasUnitBlock (𝟙 M) :=
  ⟨M, inferInstance, 𝟙 M, 𝟙 M, by simp⟩

variable {X₁ X₂ Y₁ Y₂ : FGModuleCat.{u} R} {f₁₁ : X₁ ⟶ Y₁} {f₁₂ : X₁ ⟶ Y₂} {f₂₁ : X₂ ⟶ Y₁}
  {f₂₂ : X₂ ⟶ Y₂}

theorem HasUnitBlock.ofComponents₁₁ (h : HasUnitBlock f₁₁) :
    HasUnitBlock (Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂) := by
  obtain ⟨M, hM, i, q, hiq⟩ := h
  have hc : biprod.inl ≫ Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂ ≫ biprod.fst = f₁₁ := by
    simp [Biprod.ofComponents]
  exact ⟨M, hM, i ≫ biprod.inl, biprod.fst ≫ q, by
    simp only [Category.assoc, reassoc_of% hc, hiq]⟩

theorem HasUnitBlock.ofComponents₁₂ (h : HasUnitBlock f₁₂) :
    HasUnitBlock (Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂) := by
  obtain ⟨M, hM, i, q, hiq⟩ := h
  have hc : biprod.inl ≫ Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂ ≫ biprod.snd = f₁₂ := by
    simp [Biprod.ofComponents]
  exact ⟨M, hM, i ≫ biprod.inl, biprod.snd ≫ q, by
    simp only [Category.assoc, reassoc_of% hc, hiq]⟩

theorem HasUnitBlock.whiskerLeft_unit {A B : FGModuleCat.{u} R} {f : A ⟶ B}
    (h : HasUnitBlock f) : HasUnitBlock (FGModuleCat.of R R ◁ f) := by
  obtain ⟨M, hM, i, q, hiq⟩ := h
  refine ⟨FGModuleCat.of R R ⊗ M, nontrivial_unit_tensor M, FGModuleCat.of R R ◁ i,
    FGModuleCat.of R R ◁ q, ?_⟩
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, hiq, whiskerLeft_id]

/-- An `I`-small map with `I` in the Jacobson radical has no identity block. -/
theorem HasUnitBlock.not_small {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥) {A B : FGModuleCat.{u} R}
    {f : A ⟶ B} (h : HasUnitBlock f) (hf : Small I f.hom) : False := by
  obtain ⟨M, hM, i, q, hiq⟩ := h
  have hs : Small I (i.hom ≫ f.hom ≫ q.hom) := Small.comp_left _ (Small.comp_right hf _)
  have : i.hom ≫ f.hom ≫ q.hom = 𝟙 M.obj := congrArg (fun φ ↦ φ.hom) hiq
  rw [this] at hs
  exact not_subsingleton M (subsingleton_of_small_id hI M.obj hs)

end Block

/-- The generator `eᵢ` has an identity block in its component `X₀ → X₁`. -/
theorem hasUnitBlock_gen [Nontrivial R] :
    ∀ (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)), HasUnitBlock (gen n p i).1
  | 0, p, _ => by
    have : Nontrivial (FGModuleCat.of R R) := ‹Nontrivial R›
    exact hasUnitBlock_id (FGModuleCat.of R R)
  | n + 1, p, i => by
    cases i using Fin.cases with
    | zero =>
      have := nontrivial_koszulTensor_X₀ n fun i ↦ p i.succ
      have hN := nontrivial_unit_tensor (koszulTensor n fun i ↦ p i.succ).obj.X₀
      refine HasUnitBlock.ofComponents₁₁ ?_
      change HasUnitBlock (𝟙 (FGModuleCat.of R R) ▷ (koszulTensor n fun i ↦ p i.succ).obj.X₀)
      rw [id_whiskerRight]
      exact hasUnitBlock_id _
    | succ j =>
      exact HasUnitBlock.ofComponents₁₂
        (HasUnitBlock.whiskerLeft_unit (hasUnitBlock_gen n (fun i ↦ p i.succ) j))

section Classes

open JainFirst.MatrixFactorization

variable {w : R} (X : TauCeti.MatrixFactorization R w)

local notation "D" => JainFirst.MatrixFactorization.toModuleDuplex X

/-- An odd cochain of `X.obj` (in `FGModuleCat`) as an odd cochain of the Hom complex
`periodicHom X X` (in `ModuleCat`). -/
def toModOdd (φ : OddCochain X.obj X.obj) : (D).OddCochain D := (φ.1.hom, φ.2.hom)

/-- An even cochain of `X.obj` as an even cochain of `periodicHom X X`. -/
def toModEven (φ : EvenCochain X.obj X.obj) : (D).EvenCochain D := (φ.1.hom, φ.2.hom)

theorem oddDifferential_toModOdd (φ : OddCochain X.obj X.obj) :
    (D).oddDifferential D (toModOdd X φ) = toModEven X (oddDifferential _ _ φ) := by
  rw [CurvedDuplex.oddDifferential_apply, CurvedDuplex.oddDifferential_apply]
  rfl

theorem compOddOdd_toModOdd (φ ψ : OddCochain X.obj X.obj) :
    compOddOdd (toModOdd X φ) (toModOdd X ψ) = toModEven X (compOddOdd φ ψ) := by
  ext <;> simp only [compOddOdd_fst, compOddOdd_snd] <;> rfl

theorem toModEven_smul_id (r : R) :
    toModEven X (r • ((𝟙 _, 𝟙 _) : EvenCochain X.obj X.obj)) =
      r • ((𝟙 _, 𝟙 _) : (D).EvenCochain D) := rfl

/-- An odd cocycle of `X.obj` as an odd cocycle of `periodicHom X X`. -/
def oddCocycleOf (φ : OddCochain X.obj X.obj) (hφ : oddDifferential _ _ φ = 0) :
    LinearMap.ker (oddShort X).g.hom :=
  ⟨toModOdd X φ, by
    rw [LinearMap.mem_ker, oddShort_g, oddDifferential_toModOdd, hφ]
    rfl⟩

variable {X}

/-- An odd cocycle whose component `X₀ → X₁` has an identity block is not a coboundary. -/
theorem oddClass_ne_zero_of_hasUnitBlock {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    (h₀ : Small I X.obj.d₀) (φ : OddCochain X.obj X.obj)
    (hφ : oddDifferential _ _ φ = 0) (hb : HasUnitBlock φ.1) :
    oddClass X (oddCocycleOf X φ hφ) ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := (oddClass_eq_zero_iff X _).mp h
  have hfst : f.1 ≫ (D).d₀ - (D).d₀ ≫ f.2 = φ.1.hom := by
    have := congrArg Prod.fst hf
    rw [CurvedDuplex.evenDifferential_apply] at this
    exact this
  have hs : Small I (f.1 ≫ (D).d₀ - (D).d₀ ≫ f.2) :=
    sub_mem (Small.comp_left _ h₀.fgHom) (Small.comp_right h₀.fgHom _)
  rw [hfst] at hs
  exact hb.not_small hI hs

end Classes

section Koszul

variable {I : Ideal R}

/-- The generator `eᵢ` as an odd cocycle of `periodicHom K K`. -/
def genCocycle (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)) :
    LinearMap.ker (oddShort (koszulTensor n p)).g.hom :=
  oddCocycleOf (koszulTensor n p) (gen n p i) (oddDifferential_gen n p i)

/-- The class `[eᵢ] ∈ H¹(End K)`. -/
def genClass (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)) :
    (JainFirst.MatrixFactorization.periodicHom (koszulTensor n p) (koszulTensor n p)).homology 1 :=
  oddClass _ (genCocycle n p i)

/-- **Each odd generator class `[eᵢ]` is nonzero in `H¹(End K)`.** -/
theorem genClass_ne_zero [Nontrivial R] (hI : I ≤ Ideal.jacobson ⊥) (n : ℕ)
    (p : Fin (n + 1) → R × R) (hp : ∀ i, (p i).1 ∈ I) (i : Fin (n + 1)) :
    genClass n p i ≠ 0 :=
  oddClass_ne_zero_of_hasUnitBlock hI (small_koszulTensor n p hp).1 _ _
    (hasUnitBlock_gen n p i)

/-- **`H¹(End K)` is nonzero** for the `N`-variable Koszul factorization. -/
theorem nontrivial_oddEndHomology_koszulTensor [Nontrivial R] (hI : I ≤ Ideal.jacobson ⊥)
    (n : ℕ) (p : Fin (n + 1) → R × R) (hp : ∀ i, (p i).1 ∈ I) :
    Nontrivial ((JainFirst.MatrixFactorization.periodicHom (koszulTensor n p)
      (koszulTensor n p)).homology 1) :=
  ⟨⟨_, 0, genClass_ne_zero hI n p hp 0⟩⟩

/-- The Clifford relations transported to the cochains of `periodicHom K K`:
`eᵢ eᵢ = -vᵢ · id`. -/
theorem compOddOdd_genCocycle_self (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)) :
    compOddOdd (genCocycle n p i).1 (genCocycle n p i).1 =
      (-(p i).2) • ((𝟙 _, 𝟙 _) : (JainFirst.MatrixFactorization.toModuleDuplex
        (koszulTensor n p)).EvenCochain (JainFirst.MatrixFactorization.toModuleDuplex
        (koszulTensor n p))) := by
  change compOddOdd (toModOdd _ (gen n p i)) (toModOdd _ (gen n p i)) = _
  rw [compOddOdd_toModOdd, compOddOdd_gen_self]
  rfl

/-- The Clifford relations transported to the cochains of `periodicHom K K`:
`eᵢ eⱼ + eⱼ eᵢ = 0` for `i ≠ j`. -/
theorem compOddOdd_genCocycle_anticomm (n : ℕ) (p : Fin (n + 1) → R × R) (i j : Fin (n + 1))
    (hij : i ≠ j) :
    compOddOdd (genCocycle n p i).1 (genCocycle n p j).1 +
      compOddOdd (genCocycle n p j).1 (genCocycle n p i).1 = 0 := by
  change compOddOdd (toModOdd _ (gen n p i)) (toModOdd _ (gen n p j)) +
    compOddOdd (toModOdd _ (gen n p j)) (toModOdd _ (gen n p i)) = 0
  rw [compOddOdd_toModOdd, compOddOdd_toModOdd]
  have h := congrArg (toModEven (koszulTensor n p)) (compOddOdd_gen_anticomm n p i j hij)
  exact h

end Koszul

end JainFirst.KoszulEndomorphismTensor
