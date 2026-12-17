module

public import JainFirst.PaperFaithful.Pearl.FiniteCounts
public import JainFirst.PaperFaithful.PearlSteps
public import JainFirst.PSSClassCounts
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.J0TriangleMarkedIsolation
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.Floer.V2.TriangleSweep
import all JainFirst.LocalPearlCounts
import all JainFirst.TrineFloerWeights
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
# Actual J0 evaluation fibres and the integral boundary identity

The trine curvature cycle below counts the actual product-complex evaluation fibre.
The three-class formula follows from the integrated holomorphic-disc classification.
Its identification with a pearl nullary operation remains an adaptation, expressed by
an exhaustive class-preserving equivalence, rather than by a curvature formula assumed
on an arbitrary table.

BC12, proof of Proposition 3.3.1, equation (17), is an identity in integral first
homology. The reduction lemma does not discard torsion. The source's complex
critical-locus criterion on the torsion-free part of first homology is not used.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- LI04, literature. The exact algebraic content of BC12 equation (17) for the supplied
integral evaluation pushforward, degree and boundary class. Here `cycle` must be the
pushforward of the oriented two-marked fibre's fundamental cycle. This definition does
not construct that cycle or prove the cited assertion for an arbitrary element. -/
def BC12IntegralBoundaryCycle {H : Type} [AddCommGroup H]
    (dimension : ℕ) (degree : ℤ) (boundary cycle : H) : Prop :=
  cycle = ((-1 : ℤ) ^ dimension * degree) • boundary

/-- LI04, literature. Reduction of equation (17) modulo two preserves torsion and removes
the orientation sign. The reduction map is additive on integral homology. -/
theorem boundaryCycle_modTwo {H A : Type} [AddCommGroup H] [AddCommGroup A]
    [Module (ZMod 2) A] (reduce : H →+ A) (dimension : ℕ) (degree : ℤ)
    (boundary cycle : H)
    (h : BC12IntegralBoundaryCycle dimension degree boundary cycle) :
    reduce cycle = (degree : ZMod 2) • reduce boundary := by
  rw [BC12IntegralBoundaryCycle] at h
  rw [h, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 2)]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    CharTwo.neg_eq, one_pow, one_mul]

/-- CE04, construction-existence. The actual Maslov-two product-complex evaluation fibre.
Its finiteness is already proved in `J0TriangleMarkedIsolation`. -/
abbrev TriangleEvaluationFibre (p : triangle) :=
  MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
    (fun B ↦ trineRelativeMaslov B) p

/-- AD03, adaptation. The full integral class of an actual evaluated J0 disc. -/
def triangleEvaluationClass (p : triangle) (u : TriangleEvaluationFibre p) :
    IntegralTrineRelativeSecondHomology := u.1.val

/-- DS02/AD03, adaptation. The actual class-refined curvature cycle before weighting. -/
def triangleEvaluationCycle (p : triangle) :
    AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology :=
  modTwoClassCount (triangleEvaluationClass p)

private theorem classCount_eq_sum {T Λ : Type} [Finite T] [Fintype T] (a : T → Λ) :
    modTwoClassCount a = ∑ u : T, AddMonoidAlgebra.single (a u) 1 := by
  unfold modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite T) (inferInstance : Fintype T)]

/-- DS02/AD03, adaptation. Classification of actual J0 discs proves the entire curvature
cycle is supported on the three diagonal classes, with the actual evaluation counts. -/
theorem triangleEvaluationCycle_eq (p : triangle) :
    triangleEvaluationCycle p =
      ∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i)
        (triangleEvaluationCount triangleProductStructure p i) := by
  classical
  let e := triangleEvaluationPartition (J := triangleProductStructure) (p := p)
    triangle_product_maslovTwo_support
  have he := PSS.classCount_equiv e
    (fun u ↦ trineDiagonalBasis u.1) (triangleEvaluationClass p) (fun _ ↦ rfl)
  rw [triangleEvaluationCycle, ← he]
  let (i : Fin 3) := Fintype.ofFinite
    (DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) p)
  simp only [classCount_eq_sum]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  ext B
  simp [triangleEvaluationCount, discEvaluationCount, Nat.card_eq_fintype_card,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- DS02, adaptation. The three actual J0 classes have one common mod-two evaluation
count. This is an equality of complete class cycles, not an equality of weighted sums. -/
theorem triangleEvaluationCycle_common (p : triangle) :
    triangleEvaluationCycle p = ∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i)
      (triangleEvaluationCount triangleProductStructure p 0) := by
  rw [triangleEvaluationCycle_eq]
  simp_rw [triangle_evaluationCounts_equal p]

/-- AD03, adaptation. The actual boundary sweep computes the classwise Kronecker pairing
used by the first pearl coefficient. No two-marked moduli pushforward is constructed here. -/
theorem triangleSweep_pairing (p : triangle)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (ha : a ≠ 0)
    (i : Fin 3) :
    (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 a
      (V2.triangleSweepClass triangleProductStructure p i) =
        triangleEvaluationCount triangleProductStructure p i := by
  rw [V2.triangleSweepClass_eq, map_smul,
    trine_kronecker_discBoundaryModTwo i a ha, smul_eq_mul, mul_one]

/-- AD04, adaptation. Once the actual first pearl entry has been identified with the
actual sweep pairing, it equals the class-refined J0 curvature cycle. This is an
unweighted identity; compatible weights are not an assumption. -/
theorem triangle_firstEntry_eq_evaluationCycle (counts : TrinePearlCounts) (p : triangle)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (ha : a ≠ 0)
    (hfirst : TrianglePearlFirstDifferential counts a
      (V2.triangleSweepClass triangleProductStructure p)) :
    counts.singleCoeff ![1] 0 = triangleEvaluationCycle p := by
  rw [triangleEvaluationCycle_eq]
  change counts.singleCoeff ![1] 0 = _ at hfirst ⊢
  rw [hfirst]
  simp_rw [triangleSweep_pairing p a ha]


/-- AD04, adaptation. Nullary pearl configurations are exactly the actual one-marked
J0 discs through p, with their full class. Other outputs have no nullary configurations.
This is a geometric realization obligation, not an assumed curvature-count equality. -/
def TriangleNullaryRealization
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology) (p : triangle) :
    Prop :=
  (∀ z : Fin 4, z ≠ 0 → IsEmpty (D.moduli 0 ![] z)) ∧
    ∃ e : D.moduli 0 ![] 0 ≃ TriangleEvaluationFibre p,
      ∀ u, D.relClass 0 ![] 0 u = triangleEvaluationClass p (e u)

/-- AD04, adaptation. An exhaustive class-preserving identification with the actual
J0 evaluation fibre supplies the curvature identity consumed by the local calculation. -/
theorem triangleCurvature_of_nullaryRealization
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (hf : D.FiniteFibres) (p : triangle) (h : TriangleNullaryRealization D p) :
    TrianglePearlCurvature (D.counts hf)
      (triangleEvaluationCount triangleProductStructure p) := by
  let : ∀ n x z, Finite (D.moduli n x z) := hf
  intro z
  change modTwoClassCount (D.relClass 0 ![] z) = _
  by_cases hz : z = 0
  · subst z
    obtain ⟨e, he⟩ := h.2
    rw [ite_eq_left rfl, ← triangleEvaluationCycle_eq]
    exact PSS.classCount_equiv e _ (triangleEvaluationClass p) he
  · let : IsEmpty (D.moduli 0 ![] z) := h.1 z hz
    simp only [hz, ite_false, modTwoClassCount, Fintype.sum_empty]

/-- AD03/AD04, adaptation. The target nullary evaluation configurations at a specified
output. Only the degree-zero output carries the actual J0 evaluation fibre. -/
def TriangleNullaryEvaluationFibre (p : triangle) (z : Fin 4) :=
  {_u : TriangleEvaluationFibre p // z = 0}

private instance nullaryEvaluationFinite (p : triangle) (z : Fin 4) :
    Finite (TriangleNullaryEvaluationFibre p z) :=
  inferInstanceAs (Finite {_u : TriangleEvaluationFibre p // z = 0})

/-- AD03/AD04, adaptation. The class of a target nullary configuration is the class of
its actual holomorphic disc. -/
def triangleNullaryEvaluationClass (p : triangle) (z : Fin 4)
    (u : TriangleNullaryEvaluationFibre p z) : IntegralTrineRelativeSecondHomology :=
  triangleEvaluationClass p u.val

private theorem nullaryEvaluation_count (p : triangle) (z : Fin 4) :
    modTwoClassCount (triangleNullaryEvaluationClass p z) =
      if z = 0 then triangleEvaluationCycle p else 0 := by
  classical
  by_cases hz : z = 0
  · subst z
    rw [ite_eq_left rfl]
    let e : TriangleNullaryEvaluationFibre p 0 ≃ TriangleEvaluationFibre p :=
      { toFun := Subtype.val
        invFun := fun u ↦ ⟨u, rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact PSS.classCount_equiv e _ (triangleEvaluationClass p) (fun _ ↦ rfl)
  · let : IsEmpty (TriangleNullaryEvaluationFibre p z) := ⟨fun u ↦ hz u.property⟩
    simp only [hz, ite_false, modTwoClassCount, Fintype.sum_empty]

/-- AD03/AD04, adaptation. Comparison to J0 may be an actual fibre equivalence, or a
classwise compact one-manifold cobordism with exactly the native and J0 evaluation
configurations as boundary. The second option asks only for count invariance and does
not strengthen it to an equality of integer fibre cardinalities. -/
def TriangleNullaryComparison
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology) (p : triangle) :
    Prop :=
  TriangleNullaryRealization D p ∨
    ∃ (Interior : Fin 4 → IntegralTrineRelativeSecondHomology → Type)
      (topology : ∀ z B, TopologicalSpace (Interior z B)), letI := topology
      ∀ z, PSS.BoundaryCompactification (Interior z)
        (Sum.elim (D.relClass 0 ![] z) (triangleNullaryEvaluationClass p z))

/-- AD03/AD04, adaptation. Either exact J0 realization or a genuine class-preserving
cobordism supplies the curvature identity. No bijection is required in the cobordism case. -/
theorem triangleCurvature_of_nullaryComparison
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (hf : D.FiniteFibres) (p : triangle) (h : TriangleNullaryComparison D p) :
    TrianglePearlCurvature (D.counts hf)
      (triangleEvaluationCount triangleProductStructure p) := by
  rcases h with h | ⟨Interior, topology, hc⟩
  · exact triangleCurvature_of_nullaryRealization D hf p h
  · let := topology
    let : ∀ n x z, Finite (D.moduli n x z) := hf
    intro z
    change modTwoClassCount (D.relClass 0 ![] z) = _
    have he := PSS.classCount_eq_of_boundaryEven (D.relClass 0 ![] z)
      (triangleNullaryEvaluationClass p z)
      (PSS.boundaryEven_of_compactification (Interior z) _ (hc z))
    simpa only [nullaryEvaluation_count, triangleEvaluationCycle_eq] using he

/-- LI04/AD04, adaptation. The supplied cycles are the actual two-marked evaluation
pushforwards, reduced modulo two. Their comparison with the actual J0 one-marked sweep
includes vanishing outside the three classified Maslov-two classes. Native construction
of these pushforward cycles and the comparison remain open. -/
def TriangleMarkedCycleComparison
    (cycle : IntegralTrineRelativeSecondHomology → TrineModTwoH₁) (p : triangle) : Prop := by
  classical
  exact ∀ B, cycle B = ∑ i : Fin 3, if B = trineDiagonalBasis i then
    V2.triangleSweepClass triangleProductStructure p i else 0

/-- AD04, adaptation. The exact incidence-count comparison for the actual unary pearl
entry, in every integral relative class. It must use the actual cycle above; equation
(17) by itself does not identify this native pearl incidence problem. -/
def TriangleFirstIncidence
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1)
    (cycle : IntegralTrineRelativeSecondHomology → TrineModTwoH₁) : Prop :=
  ∀ B, (Nat.card {u : D.moduli 1 ![1] 0 // D.relClass 1 ![1] 0 u = B} : ZMod 2) =
    (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 a (cycle B)

/-- AD04, adaptation. The marked-cycle and native incidence comparisons supply the
first-entry identity. This theorem makes no assumption about a weighted differential. -/
theorem triangleFirstDifferential_of_markedIncidence
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (hf : D.FiniteFibres) (p : triangle)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1)
    (cycle : IntegralTrineRelativeSecondHomology → TrineModTwoH₁)
    (hc : TriangleMarkedCycleComparison cycle p) (hi : TriangleFirstIncidence D a cycle) :
    TrianglePearlFirstDifferential (D.counts hf) a
      (V2.triangleSweepClass triangleProductStructure p) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [D.counts_coefficient hf, hi, hc]
  simp only [map_sum, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hB : B = trineDiagonalBasis i
  · simp [hB]
  · simp [hB, Ne.symm hB]

end JainFirst.PaperFaithful.Pearl
