module

public import JainFirst.Unconditional.Torus.KoszulEvaluation
public import JainFirst.MatrixFactorizationDG
public import Mathlib.LinearAlgebra.Matrix.ToLin
import all JainFirst.MatrixFactorizationDG

/-!
# S3 (literal form): even-corner evaluation on the Hom complex of a curved duplex

Let `U : O → CurvedDuplex (ModuleCat R) w₀` be a family of duplexes, `X : O`, and
`P = U X`. A cochain `c = ((f₀, f₁), (h₀, h₁))` of `CurvedDuplexDG.Cochains U X X` is the
endomorphism `(v₀, v₁) ↦ (f₀ v₀ + h₁ v₁, h₀ v₀ + f₁ v₁)` of `X₀ × X₁` (`cochainToEnd`), a linear
equivalence under which the Hom differential `CurvedDuplexDG.differential U X X` is the graded
commutator with `δ_P (v₀, v₁) = (d₁ v₁, d₀ v₀)` (characteristic two).

Given a linear equivalence `eV : X₀ × X₁ ≃ (ι → Bool) → R` carrying `δ_P` to the factorwise
Koszul differential `koszulDiff t u u'` (this is what step (1) of the M4 route provides for the
literal mixed factorization), the evaluation

`cochainEval eV c = (σ ↦ (eV (c (eV⁻¹ e_∅))) σ mod (t))`

is a chain map to a zero-differential module with

* `cochainEval_ker`: every cocycle with zero evaluation is a coboundary (the input `hker` of
  `homologyMap_bijective_of_evaluation`);
* `exists_cocycle_cochainEval`: every residue vector is the evaluation of a cocycle;
* `cochainEval_homologyMap_bijective`: `H(Cochains U X X) ≃ (ι → Bool) → R ⧸ (t)`.

This is package S3 (= M4.2) of `research/agents/gate7/STATE.md`, in the literal Hom complex of
`JainFirst.MatrixFactorization.dgCategory`.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.CurvedDuplex Matrix

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false

universe u v w

section Total

variable {R : Type u} [CommRing R] {w₀ : R} (P : CurvedDuplex (ModuleCat.{v} R) w₀)

/-- A Hom-complex cochain of `P` as an endomorphism of `X₀ × X₁`:
`((f₀, f₁), (h₀, h₁)) ↦ ((v₀, v₁) ↦ (f₀ v₀ + h₁ v₁, h₀ v₀ + f₁ v₁))`. -/
def cochainToEnd : (EvenCochain P P × OddCochain P P) →ₗ[R] Module.End R (P.X₀ × P.X₁) where
  toFun c := LinearMap.coprod (LinearMap.prod c.1.1.hom c.2.1.hom)
    (LinearMap.prod c.2.2.hom c.1.2.hom)
  map_add' c c' := by
    ext v <;> simp
  map_smul' r c := by
    ext v <;> simp

theorem cochainToEnd_apply (c : EvenCochain P P × OddCochain P P) (v : P.X₀ × P.X₁) :
    cochainToEnd P c v = (c.1.1.hom v.1 + c.2.2.hom v.2, c.2.1.hom v.1 + c.1.2.hom v.2) := by
  obtain ⟨v₀, v₁⟩ := v
  rfl

/-- The blocks of an endomorphism of `X₀ × X₁`, as a Hom-complex cochain. -/
def endToCochain : Module.End R (P.X₀ × P.X₁) →ₗ[R] (EvenCochain P P × OddCochain P P) where
  toFun T :=
    ((ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ T ∘ₗ LinearMap.inl R _ _),
        ModuleCat.ofHom (LinearMap.snd R _ _ ∘ₗ T ∘ₗ LinearMap.inr R _ _)),
      (ModuleCat.ofHom (LinearMap.snd R _ _ ∘ₗ T ∘ₗ LinearMap.inl R _ _),
        ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ T ∘ₗ LinearMap.inr R _ _)))
  map_add' T T' := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext <;> simp
  map_smul' r T := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext <;> simp

/-- Cochains are the endomorphisms of `X₀ × X₁`. -/
def cochainEndEquiv : (EvenCochain P P × OddCochain P P) ≃ₗ[R] Module.End R (P.X₀ × P.X₁) :=
  LinearEquiv.ofLinearMap (cochainToEnd P) (endToCochain P)
    (by
      refine LinearMap.ext fun T ↦ LinearMap.ext fun v ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, cochainToEnd_apply]
      have hv : v = (v.1, 0) + (0, v.2) := by simp
      conv_rhs => rw [hv, map_add]
      rfl)
    (by
      refine LinearMap.ext fun c ↦ ?_
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_) <;>
        simp [endToCochain, cochainToEnd_apply])

/-- The total differential `(v₀, v₁) ↦ (d₁ v₁, d₀ v₀)` of the duplex. -/
def duplexTotalDiff : Module.End R (P.X₀ × P.X₁) :=
  LinearMap.coprod (LinearMap.inr R _ _ ∘ₗ P.d₀.hom) (LinearMap.inl R _ _ ∘ₗ P.d₁.hom)

theorem duplexTotalDiff_apply (v : P.X₀ × P.X₁) :
    duplexTotalDiff P v = (P.d₁.hom v.2, P.d₀.hom v.1) := by
  obtain ⟨v₀, v₁⟩ := v
  simp [duplexTotalDiff]

end Total

section Differential

variable {R : Type u} [CommRing R] [CharP R 2] {w₀ : R} {O : Type w}
  (U : O → CurvedDuplex (ModuleCat.{v} R) w₀) (X : O)

omit [CharP R 2] in
/-- The Hom differential squares to zero. -/
theorem duplexDifferential_comp_self :
    CurvedDuplexDG.differential U X X ∘ₗ CurvedDuplexDG.differential U X X = 0 := by
  refine LinearMap.ext fun c ↦ Prod.ext ?_ ?_
  · exact LinearMap.congr_fun (oddDifferential_comp_evenDifferential (U X) (U X)) c.1
  · exact LinearMap.congr_fun (evenDifferential_comp_oddDifferential (U X) (U X)) c.2

private theorem neg_eq_self_of_charTwo {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    -x = x := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R x, CharTwo.two_eq_zero, zero_smul]

/-- **The Hom differential is the graded commutator with the total differential**
(characteristic two). -/
theorem cochainToEnd_differential (c : CurvedDuplexDG.Cochains U X X) :
    cochainToEnd (U X) (CurvedDuplexDG.differential U X X c) =
      duplexTotalDiff (U X) * cochainToEnd (U X) c +
        cochainToEnd (U X) c * duplexTotalDiff (U X) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.add_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, cochainToEnd_apply,
    cochainToEnd_apply, duplexTotalDiff_apply, cochainToEnd_apply, duplexTotalDiff_apply]
  change ((((U X).oddDifferential (U X) c.2).1.hom v.1 +
      ((U X).evenDifferential (U X) c.1).2.hom v.2,
      ((U X).evenDifferential (U X) c.1).1.hom v.1 +
        ((U X).oddDifferential (U X) c.2).2.hom v.2)) = _
  simp only [evenDifferential_apply, oddDifferential_apply, ModuleCat.hom_add,
    ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_add, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> simp only <;> rw [sub_eq_add_neg, neg_eq_self_of_charTwo (R := R)] <;> abel

end Differential

section Matrix

variable {R : Type u} [CommRing R] {w₀ : R} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (P : CurvedDuplex (ModuleCat.{v} R) w₀) (eV : (P.X₀ × P.X₁) ≃ₗ[R] ((ι → Bool) → R))

/-- Cochains as matrices in the coordinates `eV`. -/
def cochainMatrixEquiv :
    (EvenCochain P P × OddCochain P P) ≃ₗ[R] Matrix (ι → Bool) (ι → Bool) R :=
  (cochainEndEquiv P).trans (eV.conj.trans LinearMap.toMatrix')

theorem cochainMatrixEquiv_apply (c : EvenCochain P P × OddCochain P P) (y x : ι → Bool) :
    cochainMatrixEquiv P eV c y x = eV (cochainToEnd P c (eV.symm (Pi.single x 1))) y := rfl

/-- The even-corner evaluation of a cochain modulo `I`. -/
def cochainEval (I : Ideal R) :
    (EvenCochain P P × OddCochain P P) →ₗ[R] ((ι → Bool) → R ⧸ I) :=
  residueEval I ∘ₗ (cochainMatrixEquiv P eV).toLinearMap

/-- `cochainEval c σ` is the `σ`-coordinate of `c (e_∅)`, `e_∅ = eV⁻¹ (single ∅ 1)`, mod `I`. -/
theorem cochainEval_apply (I : Ideal R) (c : EvenCochain P P × OddCochain P P) (σ : ι → Bool) :
    cochainEval P eV I c σ =
      Submodule.Quotient.mk (eV (cochainToEnd P c (eV.symm (Pi.single evenCorner 1))) σ) := rfl

end Matrix

section Evaluation

variable {R : Type u} [CommRing R] [CharP R 2] {w₀ : R} {O : Type w}
  (U : O → CurvedDuplex (ModuleCat.{v} R) w₀) (X : O)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (eV : ((U X).X₀ × (U X).X₁) ≃ₗ[R] ((ι → Bool) → R))
  {t u : ι → R} {u' : ι → Rˣ}

/-- `eV` carries the total differential of `U X` to the factorwise Koszul differential. -/
def CarriesKoszul (t u : ι → R) (u' : ι → Rˣ) : Prop :=
  ∀ v, eV (duplexTotalDiff (U X) v) = koszulDiff t u (fun i ↦ (u' i : R)) *ᵥ eV v

variable {U X eV}

omit [CharP R 2] in
theorem conj_duplexTotalDiff (hδ : CarriesKoszul U X eV t u u') :
    eV.conj (duplexTotalDiff (U X)) = Matrix.toLin' (koszulDiff t u (fun i ↦ (u' i : R))) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearEquiv.conj_apply_apply, hδ, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]

/-- **The matrix of the Hom differential is the `End` differential of the Koszul model.** -/
theorem cochainMatrixEquiv_differential (hδ : CarriesKoszul U X eV t u u')
    (c : CurvedDuplexDG.Cochains U X X) :
    cochainMatrixEquiv (U X) eV (CurvedDuplexDG.differential U X X c) =
      endDiff (koszulDiff t u (fun i ↦ (u' i : R))) (cochainMatrixEquiv (U X) eV c) := by
  change LinearMap.toMatrix' (eV.conj (cochainToEnd (U X) (CurvedDuplexDG.differential U X X c))) =
    endDiff _ (LinearMap.toMatrix' (eV.conj (cochainToEnd (U X) c)))
  rw [cochainToEnd_differential, map_add, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearEquiv.conj_comp, LinearEquiv.conj_comp, conj_duplexTotalDiff hδ, map_add,
    LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', endDiff_apply]

theorem cochainEval_comp_differential (hδ : CarriesKoszul U X eV t u u') :
    cochainEval (U X) eV (Ideal.span (Set.range t)) ∘ₗ CurvedDuplexDG.differential U X X =
      (0 : ((ι → Bool) → R ⧸ Ideal.span (Set.range t)) →ₗ[R] _) ∘ₗ
        cochainEval (U X) eV (Ideal.span (Set.range t)) := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, cochainEval,
    LinearMap.comp_apply, LinearEquiv.coe_coe, cochainMatrixEquiv_differential hδ,
    residueEval_endDiff]

/-- **S3, kernel form (literal Hom complex).** Every cocycle of the Hom complex of `U X` whose
even-corner evaluation vanishes modulo `(t)` is a coboundary. This is the hypothesis `hker` of
`homologyMap_bijective_of_evaluation`. -/
theorem cochainEval_ker (hδ : CarriesKoszul U X eV t u u')
    (hreg : ∀ (V : Finset ι) (m : ι), m ∉ V → ∀ s : R, t m * s ∈ Koszul.spanOf t V →
      s ∈ Koszul.spanOf t V) :
    ∀ e ∈ LinearMap.ker (CurvedDuplexDG.differential U X X),
      cochainEval (U X) eV (Ideal.span (Set.range t)) e = 0 →
        e ∈ LinearMap.range (CurvedDuplexDG.differential U X X) := by
  intro e he hev
  have hφ : endDiff (koszulDiff t u (fun i ↦ (u' i : R))) (cochainMatrixEquiv (U X) eV e) = 0 := by
    rw [← cochainMatrixEquiv_differential hδ, LinearMap.mem_ker.mp he, map_zero]
  obtain ⟨ψ, hψ⟩ := exists_endDiff_eq_of_residueEval_eq_zero hreg _ hφ hev
  refine ⟨(cochainMatrixEquiv (U X) eV).symm ψ, ?_⟩
  apply (cochainMatrixEquiv (U X) eV).injective
  rw [cochainMatrixEquiv_differential hδ, LinearEquiv.apply_symm_apply, hψ]

/-- **S3, surjectivity (literal Hom complex).** Every residue vector is the even-corner
evaluation of a cocycle. -/
theorem exists_cocycle_cochainEval (hδ : CarriesKoszul U X eV t u u')
    (n : (ι → Bool) → R ⧸ Ideal.span (Set.range t)) :
    ∃ e ∈ LinearMap.ker (CurvedDuplexDG.differential U X X),
      cochainEval (U X) eV (Ideal.span (Set.range t)) e = n := by
  obtain ⟨φ, hφ, hn⟩ := exists_cycle_residueEval (t := t) (u := u) (u' := u') n
  refine ⟨(cochainMatrixEquiv (U X) eV).symm φ, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    apply (cochainMatrixEquiv (U X) eV).injective
    rw [cochainMatrixEquiv_differential hδ, LinearEquiv.apply_symm_apply, hφ, map_zero]
  · rw [cochainEval, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hn]

/-- **S3 = M4.2 (literal Hom complex).** For a duplex whose total differential is the
factorwise Koszul differential of a regular sequence `t` (characteristic two), the even-corner
evaluation induces a bijection from the Hom-complex cohomology onto `(ι → Bool) → R ⧸ (t)`. -/
theorem cochainEval_homologyMap_bijective (hδ : CarriesKoszul U X eV t u u')
    (hreg : ∀ (V : Finset ι) (m : ι), m ∉ V → ∀ s : R, t m * s ∈ Koszul.spanOf t V →
      s ∈ Koszul.spanOf t V) :
    Function.Bijective (LinearMap.homologyMap (cochainEval (U X) eV (Ideal.span (Set.range t)))
      (duplexDifferential_comp_self U X) (LinearMap.zero_comp 0)
      (cochainEval_comp_differential hδ)) := by
  refine ⟨(LinearMap.homologyMap_injective_iff _ _ _ _).mpr fun e he hev ↦ ?_,
    (LinearMap.homologyMap_surjective_iff _ _ _ _).mpr fun n _ ↦ ?_⟩
  · obtain ⟨_, hz⟩ := hev
    rw [LinearMap.zero_apply] at hz
    exact cochainEval_ker hδ hreg e he hz.symm
  · obtain ⟨e, he, hn⟩ := exists_cocycle_cochainEval hδ n
    exact ⟨e, he, ⟨0, by rw [hn, sub_self, LinearMap.zero_apply]⟩⟩

end Evaluation

end JainFirst.Unconditional.Torus
