module

public import JainFirst.Floer.DiscPotential

/-!
# Class-refined finite disc sums

These identities transport the actual marked evaluation fibres, retaining their relative
classes. A bijection without the class equation is insufficient for weighted potentials.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} (J : SmoothAlmostComplexStructure I M)
  (μ : DiscClass L → ℤ) (p : L)

/-- Partition the actual Maslov-two fibre by an injective, exhaustive list of classes. -/
@[expose] def classEvaluationPartition {ι : Type*} (B : ι → DiscClass L)
    (hB : Function.Injective B) (hμ : ∀ i, μ (B i) = 2)
    (hsupport : ∀ u : HolomorphicDisc I L J,
      μ u.val.relClass = 2 → ∃ i, u.val.relClass = B i) :
    (Σ i, DiscEvaluationFiber J (B i) p) ≃ MaslovTwoEvaluationFiber J μ p := by
  let f : (Σ i, DiscEvaluationFiber J (B i) p) → MaslovTwoEvaluationFiber J μ p :=
    fun u ↦ ⟨⟨B u.1, hμ u.1⟩, u.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ he
    have hij : i = j := hB (congrArg (fun w ↦ w.1.val) he)
    subst j
    exact congrArg (Sigma.mk i) (Sigma.mk.inj he).2.eq
  · rintro ⟨⟨C, hC⟩, ⟨u, hu⟩⟩
    obtain ⟨v, rfl⟩ := Quotient.exists_rep u
    obtain ⟨i, hi⟩ := hsupport v.map (v.class_eq.symm ▸ hC)
    have hCi : C = B i := v.class_eq.symm.trans hi
    subst C
    exact ⟨⟨i, ⟨_, hu⟩⟩, rfl⟩

/-- Reindex an actual evaluation sum by a finite set, preserving every disc class. -/
theorem sum_maslovTwoEvaluationFiber_eq_sum
    {ι : Type*} [Fintype ι] [Finite (MaslovTwoEvaluationFiber J μ p)]
    (e : ι ≃ MaslovTwoEvaluationFiber J μ p) (B : ι → DiscClass L)
    (hclass : ∀ i, (e i).1.val = B i) {R : Type*} [AddCommMonoid R]
    (weight : DiscClass L → R) :
    (letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ p)
      ∑ u : MaslovTwoEvaluationFiber J μ p, weight u.1.val) = ∑ i, weight (B i) := by
  classical
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ p)
  exact (Fintype.sum_equiv e _ _ fun i ↦ (congrArg weight (hclass i)).symm).symm

/-- A class-preserving parametrization computes the potential of any prescribed lift. -/
theorem discPotential_eq_sum_of_classEquiv
    {ι : Type*} [Fintype ι] [Finite (MaslovTwoEvaluationFiber J μ p)]
    (e : ι ≃ MaslovTwoEvaluationFiber J μ p) (B : ι → DiscClass L)
    (hclass : ∀ i, (e i).1.val = B i)
    {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L)
      (ModuleCat.of ℤ (Additive kˣ)) χ) :
    discPotential J β μ p = ∑ i, (Additive.toMul (β.evaluate (B i)) : kˣ).val := by
  exact sum_maslovTwoEvaluationFiber_eq_sum J μ p e B hclass
    (fun B ↦ (Additive.toMul (β.evaluate B) : kˣ).val)

/-- The class-refined product formula for a finite disjoint union of actual factor fibres.
The premise records an equivalence of the actual moduli and its induced class map, rather
than an equality of weighted counts. -/
theorem discPotential_eq_sum_of_productEquiv
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Finite (F i)]
    [Finite (MaslovTwoEvaluationFiber J μ p)]
    (e : (Σ i, F i) ≃ MaslovTwoEvaluationFiber J μ p)
    {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (weight : ∀ i, F i → k)
    (hclass : ∀ i u,
      (Additive.toMul (β.evaluate (e ⟨i, u⟩).1.val) : kˣ).val = weight i u) :
    discPotential J β μ p =
      ∑ i, (letI := Fintype.ofFinite (F i); ∑ u : F i, weight i u) := by
  classical
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ p)
  let (i : ι) := Fintype.ofFinite (F i)
  unfold discPotential
  rw [← Fintype.sum_equiv e _ _ (fun u ↦ (hclass u.1 u.2).symm), Fintype.sum_sigma]

end JainFirst.Floer.V4
