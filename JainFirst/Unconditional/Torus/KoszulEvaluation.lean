module

public import JainFirst.Unconditional.Torus.KoszulEndBasis
public import JainFirst.Unconditional.Torus.EvaluationCriterion
public import JainFirst.KoszulJacobianAcyclic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# S3 (matrix model): evaluation at the even corner computes `H(End)` of the factorwise
Koszul matrix factorization

Let `R` be a commutative ring of characteristic two, `t : ι → R` a regular sequence in the
form used by `JainFirst.Koszul.exists_partialDiff_eq`, `u : ι → R` and `u' : ι → Rˣ`, and
`δ = koszulDiff t u u' = ∑ᵢ localOp i [[0, tᵢ uᵢ], [tᵢ u'ᵢ, 0]]` on `(ι → Bool) → R`
(`false` = even corner). On `End = Matrix (ι → Bool) (ι → Bool) R` with differential
`D φ = δ φ + φ δ`, the evaluation

`residueEval I φ = (σ ↦ φ σ ∅ mod I)`, `∅ = evenCorner = fun _ ↦ false`, `I = (t)`,

is a chain map to the zero-differential module `(ι → Bool) → R ⧸ I`, and

* every `D`-cycle `φ` with `residueEval I φ = 0` is a `D`-boundary
  (`exists_endDiff_eq_of_residueEval_eq_zero`);
* every vector is the residue of a cycle, even at chain level (`exists_cycle_evenColumn`);
* hence `residueEval` induces a bijection `H(End, D) ≃ (ι → Bool) → R ⧸ I`
  (`residueEval_homologyMap_bijective`).

Proof: in the Kronecker basis of `JainFirst.Unconditional.Torus.KoszulEndBasis`, `End` is
`⊕_σ Koszul(t)` and `residueEval` reads the empty Koszul coefficient of each summand up to the
unit `cornerWeight u' σ`; Koszul acyclicity of a regular sequence does the rest.
-/

@[expose] public section

open Matrix Finset Function JainFirst.Koszul

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The even corner `∅` (all factors at the even chord). -/
def evenCorner : ι → Bool := fun _ ↦ false

/-- The inverse units `c = u'⁻¹`, used as the coefficients of the odd null carriers. -/
def inverseUnits (u' : ι → Rˣ) : ι → R := fun i ↦ ((u' i)⁻¹ : Rˣ)

omit [Fintype ι] [DecidableEq ι] in
theorem inverseUnits_mul (u' : ι → Rˣ) (i : ι) : inverseUnits u' i * (u' i : R) = 1 :=
  Units.inv_mul (u' i)

/-- The unit by which the even column of `Θ (false, σ)` is scaled. -/
def cornerWeight (u' : ι → Rˣ) (σ : ι → Bool) : Rˣ := ∏ i, if σ i then u' i else 1

omit [DecidableEq ι] in
theorem coe_cornerWeight (u' : ι → Rˣ) (σ : ι → Bool) :
    (cornerWeight u' σ : R) = ∏ i, if σ i then (u' i : R) else 1 := by
  rw [cornerWeight, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Evaluation at the even corner, reduced modulo `I`. -/
def residueEval (I : Ideal R) :
    Matrix (ι → Bool) (ι → Bool) R →ₗ[R] ((ι → Bool) → R ⧸ I) where
  toFun φ σ := Submodule.Quotient.mk (φ σ evenCorner)
  map_add' φ ψ := by
    funext σ
    simp only [Matrix.add_apply, Pi.add_apply]
    exact Submodule.Quotient.mk_add _
  map_smul' r φ := by
    funext σ
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    exact Submodule.Quotient.mk_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem residueEval_apply (I : Ideal R) (φ : Matrix (ι → Bool) (ι → Bool) R) (σ : ι → Bool) :
    residueEval I φ σ = Submodule.Quotient.mk (φ σ evenCorner) := rfl

section Column

variable (u : ι → R) (u' : ι → Rˣ)

omit [DecidableEq ι] in
/-- **The even column of the Kronecker basis.** Only `Θ (fun i ↦ (false, y i))` has a nonzero
entry in row `y` of the even column, and that entry is the unit `cornerWeight u' y`. -/
theorem koszulTheta_evenCorner (c : ι → R) (τ : ι → Bool × Bool) (y : ι → Bool) :
    koszulTheta u (fun i ↦ (u' i : R)) c τ y evenCorner =
      if τ = (fun i ↦ (false, y i)) then (cornerWeight u' y : R) else 0 := by
  have hf (i : ι) : koszulFrame (u i) (u' i : R) (c i) (y i, false) (τ i) =
      if τ i = (false, y i) then (if y i then (u' i : R) else 1) else 0 := by
    obtain ⟨k₁, k₂⟩ := τ i
    cases hy : y i <;> cases k₁ <;> cases k₂ <;>
      simp [koszulFrame, koszulBasis, koszulNullTrue, koszulNullOdd, koszulOdd]
  rw [koszulTheta_apply]
  simp only [evenCorner, hf]
  rw [Fintype.prod_ite_zero, coe_cornerWeight]
  congr 1
  exact propext ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

end Column

section Ideal

variable (t u : ι → R) (u' : ι → R)

/-- All entries of the factorwise Koszul differential lie in `(t)`. -/
theorem koszulDiff_mem (y x : ι → Bool) :
    koszulDiff t u u' y x ∈ Ideal.span (Set.range t) := by
  rw [koszulDiff, Matrix.sum_apply]
  refine sum_mem fun i _ ↦ ?_
  rw [localOp, piKron_update_apply]
  refine Ideal.mul_mem_right _ _ ?_
  have ht : t i ∈ Ideal.span (Set.range t) := Ideal.subset_span ⟨i, rfl⟩
  simp only [koszulFactor, Matrix.of_apply]
  split_ifs
  · exact zero_mem _
  · exact Ideal.mul_mem_right _ _ ht
  · exact Ideal.mul_mem_right _ _ ht

/-- The even-corner evaluation kills `End` boundaries modulo `(t)`. -/
theorem residueEval_endDiff (φ : Matrix (ι → Bool) (ι → Bool) R) :
    residueEval (Ideal.span (Set.range t)) (endDiff (koszulDiff t u u') φ) = 0 := by
  funext σ
  rw [residueEval_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, endDiff_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine add_mem (sum_mem fun z _ ↦ Ideal.mul_mem_right _ _ (koszulDiff_mem t u u' _ _))
    (sum_mem fun z _ ↦ Ideal.mul_mem_left _ _ (koszulDiff_mem t u u' _ _))

theorem residueEval_comp_endDiff :
    residueEval (Ideal.span (Set.range t)) ∘ₗ endDiff (koszulDiff t u u') =
      (0 : ((ι → Bool) → R ⧸ Ideal.span (Set.range t)) →ₗ[R] _) ∘ₗ
        residueEval (Ideal.span (Set.range t)) := by
  ext φ : 1
  rw [LinearMap.comp_apply, residueEval_endDiff, LinearMap.comp_apply, LinearMap.zero_apply]

variable [CharP R 2]

/-- The `End` differential squares to zero (characteristic two). -/
theorem endDiff_comp_endDiff :
    endDiff (koszulDiff t u u') ∘ₗ endDiff (koszulDiff t u u') = 0 := by
  have hsq : koszulDiff t u u' * koszulDiff t u u' =
      (∑ i, t i * u i * (t i * u' i)) • (1 : Matrix (ι → Bool) (ι → Bool) R) :=
    sum_localOp_sq_eq_smul _ _ fun i ↦ koszulFactor_sq (t i) (u i) (u' i)
  ext φ : 1
  rw [LinearMap.comp_apply, endDiff_apply, endDiff_apply, LinearMap.zero_apply]
  set δ := koszulDiff t u u'
  have h : δ * (δ * φ + φ * δ) + (δ * φ + φ * δ) * δ =
      ((δ * δ) * φ + φ * (δ * δ)) + (δ * φ * δ + δ * φ * δ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [h, hsq, matrix_add_self_eq_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, matrix_add_self_eq_zero]

end Ideal

section Evaluation

variable [CharP R 2] {t u : ι → R} {u' : ι → Rˣ}

/-- Kronecker indices from a Koszul degree `K` and a corner pattern `σ`. -/
def encodeIndex (K : Finset ι) (σ : ι → Bool) : ι → Bool × Bool :=
  fun i ↦ (decide (i ∈ K), σ i)

omit [Fintype ι] [CommRing R] [CharP R 2] in
theorem update_encodeIndex (K : Finset ι) (σ : ι → Bool) (i : ι) :
    update (encodeIndex K σ) i (true, σ i) = encodeIndex (insert i K) σ := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [encodeIndex]
  · simp [encodeIndex, hj]

omit [CommRing R] [CharP R 2] in
theorem encodeIndex_filter (τ : ι → Bool × Bool) :
    encodeIndex (univ.filter fun i ↦ (τ i).1) (Prod.snd ∘ τ) = τ := by
  funext i
  simp [encodeIndex]

omit [CommRing R] [CharP R 2] in
theorem filter_encodeIndex (K : Finset ι) (σ : ι → Bool) :
    (univ.filter fun i ↦ (encodeIndex K σ i).1) = K := by
  ext i
  simp [encodeIndex]

omit [Fintype ι] [CommRing R] [CharP R 2] in
theorem snd_comp_encodeIndex (K : Finset ι) (σ : ι → Bool) :
    Prod.snd ∘ encodeIndex K σ = σ := rfl

omit [CharP R 2] in
/-- On the summand of a corner pattern `σ`, the Koszul boundary of Kronecker coordinates is
the Koszul differential of `JainFirst.Koszul.partialDiff`. -/
theorem koszulBoundary_encodeIndex (a : (ι → Bool × Bool) → R) (K : Finset ι)
    (σ : ι → Bool) :
    koszulBoundary t a (encodeIndex K σ) =
      partialDiff t univ (fun K' ↦ a (encodeIndex K' σ)) K := by
  rw [koszulBoundary_apply, partialDiff_apply, Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (encodeIndex K σ i).1 = decide (i ∈ K) := rfl
  have h2 : (encodeIndex K σ i).2 = σ i := rfl
  rw [h1, h2, update_encodeIndex]
  by_cases hi : i ∈ K <;> simp [hi]

omit [CharP R 2] in
/-- The even column of a matrix with Kronecker coordinates `a`. -/
theorem koszulSynth_evenCorner (a : (ι → Bool × Bool) → R) (y : ι → Bool) :
    koszulSynth u (fun i ↦ (u' i : R)) (inverseUnits u') a y evenCorner =
      a (fun i ↦ (false, y i)) * (cornerWeight u' y : R) := by
  rw [koszulSynth_apply_apply]
  simp_rw [koszulTheta_evenCorner, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- **Kernel of the evaluation (S3).** For a regular sequence `t` (in the form of
`JainFirst.Koszul.exists_partialDiff_eq`), every cycle of the `End` complex of the factorwise
Koszul matrix factorization whose even column vanishes modulo `(t)` is a boundary. -/
theorem exists_endDiff_eq_of_residueEval_eq_zero
    (hreg : ∀ (U : Finset ι) (m : ι), m ∉ U → ∀ s : R, t m * s ∈ spanOf t U → s ∈ spanOf t U)
    (φ : Matrix (ι → Bool) (ι → Bool) R)
    (hφ : endDiff (koszulDiff t u (fun i ↦ (u' i : R))) φ = 0)
    (hev : residueEval (Ideal.span (Set.range t)) φ = 0) :
    ∃ ψ, endDiff (koszulDiff t u (fun i ↦ (u' i : R))) ψ = φ := by
  have hc : ∀ i, inverseUnits u' i * (u' i : R) = 1 := inverseUnits_mul u'
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  set a := koszulCoord u (fun i ↦ (u' i : R)) (inverseUnits u') φ with ha
  have hφa : koszulSynth u (fun i ↦ (u' i : R)) (inverseUnits u') a = φ :=
    koszulSynth_koszulCoord hc φ
  -- the coordinates form Koszul cycles
  have hbd : koszulBoundary t a = 0 := by
    apply koszulSynth_injective hc
    rw [← endDiff_koszulSynth hc, hφa, hφ, map_zero]
  have hspan : spanOf t univ = Ideal.span (Set.range t) := by
    simp [spanOf, Set.image_univ]
  -- Koszul primitives on each corner summand
  have hY (σ : ι → Bool) : ∃ Y : Finset ι → R,
      partialDiff t univ Y = fun K ↦ a (encodeIndex K σ) := by
    have hcyc : partialDiff t univ (fun K ↦ a (encodeIndex K σ)) = 0 := by
      funext K
      rw [← koszulBoundary_encodeIndex, hbd, Pi.zero_apply, Pi.zero_apply]
    have h0 : a (encodeIndex ∅ σ) ∈ spanOf t univ := by
      have hm := congrFun hev σ
      rw [residueEval_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, ← hφa,
        koszulSynth_evenCorner] at hm
      rw [hspan]
      have he : encodeIndex (∅ : Finset ι) σ = fun i ↦ (false, σ i) := by
        funext i
        simp [encodeIndex]
      rw [he]
      exact (Ideal.mul_unit_mem_iff_mem _ (cornerWeight u' σ).isUnit).mp hm
    obtain ⟨Y, -, hY⟩ := exists_partialDiff_eq h2 hreg univ
      (x := fun K ↦ a (encodeIndex K σ)) (fun K hK ↦ absurd (subset_univ K) hK) hcyc h0
    exact ⟨Y, hY⟩
  choose Y hY using hY
  let b : (ι → Bool × Bool) → R := fun τ ↦ Y (Prod.snd ∘ τ) (univ.filter fun i ↦ (τ i).1)
  have hb (K : Finset ι) (σ : ι → Bool) : b (encodeIndex K σ) = Y σ K := by
    change Y (Prod.snd ∘ encodeIndex K σ) (univ.filter fun i ↦ (encodeIndex K σ i).1) = Y σ K
    rw [snd_comp_encodeIndex, filter_encodeIndex]
  have hbdb : koszulBoundary t b = a := by
    funext τ
    rw [← encodeIndex_filter τ, koszulBoundary_encodeIndex]
    simp_rw [hb]
    rw [hY]
  refine ⟨koszulSynth u (fun i ↦ (u' i : R)) (inverseUnits u') b, ?_⟩
  rw [endDiff_koszulSynth hc, hbdb, hφa]

/-- **Surjectivity of the evaluation, at chain level.** Every column vector is the even column
of an `End` cycle (a combination of the cycles `Θ (false, σ)`). -/
theorem exists_cycle_evenColumn (v : (ι → Bool) → R) :
    ∃ φ : Matrix (ι → Bool) (ι → Bool) R,
      endDiff (koszulDiff t u (fun i ↦ (u' i : R))) φ = 0 ∧ ∀ σ, φ σ evenCorner = v σ := by
  have hc : ∀ i, inverseUnits u' i * (u' i : R) = 1 := inverseUnits_mul u'
  let a : (ι → Bool × Bool) → R := fun τ ↦
    if ∀ i, (τ i).1 = false then v (Prod.snd ∘ τ) * ((cornerWeight u' (Prod.snd ∘ τ))⁻¹ : Rˣ)
    else 0
  have hbd : koszulBoundary t a = 0 := by
    funext τ
    rw [koszulBoundary_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · have : a (update τ i (true, (τ i).2)) = 0 := by
        simp only [a]
        rw [ite_eq_right_iff]
        intro hall
        exact absurd (hall i) (by simp)
      rw [this, mul_zero]
  refine ⟨koszulSynth u (fun i ↦ (u' i : R)) (inverseUnits u') a, ?_, fun σ ↦ ?_⟩
  · rw [endDiff_koszulSynth hc, hbd, map_zero]
  · rw [koszulSynth_evenCorner]
    simp only [a, implies_true, ↓reduceIte]
    change v σ * ((cornerWeight u' σ)⁻¹ : Rˣ) * (cornerWeight u' σ : R) = v σ
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- Every residue vector is the evaluation of an `End` cycle. -/
theorem exists_cycle_residueEval (n : (ι → Bool) → R ⧸ Ideal.span (Set.range t)) :
    ∃ φ : Matrix (ι → Bool) (ι → Bool) R,
      endDiff (koszulDiff t u (fun i ↦ (u' i : R))) φ = 0 ∧
        residueEval (Ideal.span (Set.range t)) φ = n := by
  choose v hv using fun σ ↦ Submodule.Quotient.mk_surjective _ (n σ)
  obtain ⟨φ, hφ, hcol⟩ := exists_cycle_evenColumn (t := t) (u := u) (u' := u') v
  refine ⟨φ, hφ, funext fun σ ↦ ?_⟩
  rw [residueEval_apply, hcol, hv]

/-- **S3 (matrix model): evaluation at the even corner is an isomorphism on homology.** For a
regular sequence `t` in characteristic two, `φ ↦ (φ e_∅ mod (t))` induces a bijection from the
homology of `(End, φ ↦ δ φ + φ δ)` onto `(ι → Bool) → R ⧸ (t)`. -/
theorem residueEval_homologyMap_bijective
    (hreg : ∀ (U : Finset ι) (m : ι), m ∉ U → ∀ s : R, t m * s ∈ spanOf t U → s ∈ spanOf t U) :
    Function.Bijective (LinearMap.homologyMap (residueEval (Ideal.span (Set.range t)))
      (endDiff_comp_endDiff t u (fun i ↦ (u' i : R))) (LinearMap.zero_comp 0)
      (residueEval_comp_endDiff t u (fun i ↦ (u' i : R)))) := by
  refine ⟨(LinearMap.homologyMap_injective_iff _ _ _ _).mpr fun φ hφ hev ↦ ?_,
    (LinearMap.homologyMap_surjective_iff _ _ _ _).mpr fun n _ ↦ ?_⟩
  · obtain ⟨_, hz⟩ := hev
    rw [LinearMap.zero_apply] at hz
    obtain ⟨ψ, hψ⟩ :=
      exists_endDiff_eq_of_residueEval_eq_zero hreg φ (LinearMap.mem_ker.mp hφ) hz.symm
    exact ⟨ψ, hψ⟩
  · obtain ⟨φ, hφ, hn⟩ := exists_cycle_residueEval (t := t) (u := u) (u' := u') n
    exact ⟨φ, LinearMap.mem_ker.mpr hφ, ⟨0, by rw [hn, sub_self, LinearMap.zero_apply]⟩⟩

end Evaluation

end JainFirst.Unconditional.Torus
