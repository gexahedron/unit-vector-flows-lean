module

public import JainFirst.Floer.Triangle
public import JainFirst.Floer.DiscAnalysis
public import JainFirst.TrineFloerWeights

/-!
# Triangle support and the disc potential

The Maslov-two fibre is partitioned into the three positive diagonal classes.
The chain-level cancellation uses the lift weights supplied by the checked
relative cohomology calculation.
-/

public noncomputable section

open CategoryTheory Filter Function TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

/-- The sequential Maslov-two compactness input of §4.1, in the triangle pair.
This is the no-bubble case of Lagrangian Gromov compactness (Biran–Cornea,
*Quantum structures for Lagrangian submanifolds*, §3.3) at area `2π`. -/
def TriangleMaslovTwoCompactness : Prop :=
  ∀ (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct),
    (∀ m, trineProductForm.Compatible (J m)) → StructuresConverge J triangleProductStructure →
    ∀ u : (m : ℕ) → HolomorphicDisc triangleModel triangle (J m),
      (∀ m, trineRelativeMaslov (u m).val.relClass = 2) →
      ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc triangleModel triangle triangleProductStructure),
        StrictMono σ ∧ trineRelativeMaslov v.val.relClass = 2 ∧
        DiscConvergesWithoutBubbles (fun m ↦ (u (σ m)).val) v.val ∧
        (∀ᶠ m in atTop, (u (σ m)).val.relClass = v.val.relClass)

/-- The support consequence of §4.1. On every convergent sequence of compatible structures,
all Maslov-two classes are eventually among the three diagonal classes. -/
theorem triangle_maslovTwo_support_eventually (hcompact : TriangleMaslovTwoCompactness)
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ m, trineProductForm.Compatible (J m)) (hlim : StructuresConverge J
      triangleProductStructure) :
    ∀ᶠ m in atTop, ∀ u : HolomorphicDisc triangleModel triangle (J m),
      trineRelativeMaslov u.val.relClass = 2 →
      ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i := by
  classical
  by_contra h
  have hbad : ∃ᶠ m in atTop, ∃ u : HolomorphicDisc triangleModel triangle (J m),
      trineRelativeMaslov u.val.relClass = 2 ∧
      ∀ i : Fin 3, u.val.relClass ≠ trineDiagonalBasis i := by
    refine (not_eventually.mp h).mono fun m hm ↦ ?_
    push Not at hm
    exact hm
  obtain ⟨φ, hφ, hselect⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp hbad)
  choose u hμ hu using hselect
  have hlim' : StructuresConverge (J ∘ φ) triangleProductStructure := by
    intro p s hs hsub k U hU
    exact hφ.tendsto_atTop.eventually (hlim p s hs hsub k U hU)
  obtain ⟨σ, v, _, hμv, _, hv⟩ := hcompact (J ∘ φ) (fun m ↦ hJ (φ m)) hlim' u hμ
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support v hμv
  obtain ⟨m, hm⟩ := hv.exists
  exact hu (σ m) i (hm.trans hi)

variable (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (p : triangle)

private abbrev MaslovTwoFiber :=
  MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p

variable [fin : Finite (MaslovTwoEvaluationFiber (L := triangle) J
  (fun B ↦ trineRelativeMaslov B) p)]

include fin in
private theorem triangleFibreFinite (i : Fin 3) :
    Finite (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) := by
  let f : DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p → MaslovTwoFiber J p :=
    fun u ↦ ⟨⟨trineDiagonalBasis i, trineRelativeMaslov_diagonalBasis i⟩, u⟩
  exact Finite.of_injective f (fun _ _ h ↦ (Sigma.mk.inj h).2.eq)

/-- The mod-two number of discs in the indicated diagonal class through the boundary point. -/
def triangleEvaluationCount (i : Fin 3) : ZMod 2 :=
  letI := triangleFibreFinite J p i
  discEvaluationCount (L := triangle) J (trineDiagonalBasis i) p

/-- The degree equality of §4.1, after choosing a common regular evaluation point.
The proof uses factor permutations and the no-bubble cobordism for one-marked
moduli (Biran–Cornea, *Lagrangian topology and enumerative geometry*,
Proposition 3.3.1 and Appendix A). -/
def TriangleEvaluationDegreesEqual : Prop :=
  ∀ i, triangleEvaluationCount J p i = triangleEvaluationCount J p 0

variable {J p} in
/-- The triangle's Maslov-two evaluation fibre has precisely its three class fibres
once the nearby-class support statement has been supplied. -/
def triangleEvaluationPartition
    (hsupport : ∀ u : HolomorphicDisc triangleModel triangle J,
      trineRelativeMaslov u.val.relClass = 2 →
        ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i) :
    (Σ i : Fin 3, DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) ≃
      MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p := by
  let f : (Σ i : Fin 3, DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) →
      MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p :=
    fun u ↦ ⟨⟨trineDiagonalBasis u.1, trineRelativeMaslov_diagonalBasis u.1⟩, u.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ he
    have hij : i = j := trineDiagonalBasis.injective (congrArg (fun w ↦ w.1.val) he)
    subst j
    exact congrArg (Sigma.mk i) (Sigma.mk.inj he).2.eq
  · rintro ⟨⟨B, hB⟩, ⟨u, hu⟩⟩
    obtain ⟨v, rfl⟩ := Quotient.exists_rep u
    obtain ⟨i, hi⟩ := hsupport v.map (v.class_eq.symm ▸ hB)
    have hBi : B = trineDiagonalBasis i := v.class_eq.symm.trans hi
    subst B
    exact ⟨⟨i, ⟨_, hu⟩⟩, rfl⟩

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

/-- The scalar disc potential in Lemma 4.2 vanishes for the compatible twisting
class. The remaining hypotheses are the Maslov-two support and equality of the
three finite evaluation counts for the chosen regular data. -/
theorem triangle_discPotential_eq_zero {q : Fin 3 → kˣ}
    (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : k)⁻¹) = 0)
    (hsupport : ∀ u : HolomorphicDisc triangleModel triangle J,
      trineRelativeMaslov u.val.relClass = 2 →
        ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i)
    (heq : TriangleEvaluationDegreesEqual J p) :
    discPotential (L := triangle) J lift (fun B ↦ trineRelativeMaslov B) p = 0 := by
  classical
  let e := triangleEvaluationPartition (J := J) (p := p) hsupport
  let : Finite (Σ i : Fin 3, DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) :=
    Finite.of_injective _ e.injective
  let (i : Fin 3) : Fintype (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) :=
    @Fintype.ofFinite _ (triangleFibreFinite J p i)
  let : Fintype (MaslovTwoEvaluationFiber (L := triangle) J
      (fun B ↦ trineRelativeMaslov B) p) := Fintype.ofFinite _
  unfold discPotential
  calc
    _ = ∑ u : Σ i : Fin 3, DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p,
        trineDiscWeight lift u.1 := by
      symm
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ i, ZMod.castHom (dvd_refl 2) k (triangleEvaluationCount J p i) *
        trineDiscWeight lift i := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      simp [triangleEvaluationCount, discEvaluationCount, Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ = 0 := sum_weightedTrineCounts_eq_zero _ (trineDiscWeight_sum_eq_zero hq lift) _ heq

end JainFirst.Floer
