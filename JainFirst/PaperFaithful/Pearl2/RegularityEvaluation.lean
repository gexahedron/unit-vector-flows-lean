module

public import JainFirst.PaperFaithful.Pearl.Evaluation
public import JainFirst.Native.SliceTriangleCounts
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.Native.SliceTriangleCounts
import all JainFirst.J0TriangleFiniteReduction
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.Floer.V2.TriangleSweep

/-!
# Exhaustive actual triangle fibres at the product structure

The integrated source-slice uniqueness theorem and explicit disc give one actual
orbit in each diagonal class through every boundary point. We retain the full
class in an equivalence with `Fin 3`, rather than using only equality of parities.

The boundary cycle below sums the actual boundaries of the actual disc orbits.
Its comparison with the two-marked evaluation fundamental-cycle pushforward is
still an analytic realization obligation; no such identification is assumed here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

open Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- DS02/AD03, adaptation. The actual diagonal-class evaluation fibre has exactly one
point. Its distinguished point is an actual disc orbit, obtained from the explicit disc. -/
@[instance_reducible] def triangleClassFibreUnique (i : Fin 3) (p : triangle) :
    Unique (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p) where
  default := Classical.choice (Native.Slice.Block.nonempty_triangleClassFiber i p)
  uniq _ := (Native.Slice.Block.subsingleton_triangleClassFiber i p).elim _ _

/-- DS02/AD03, adaptation. The actual one-marked classwise J0 evaluation map is a
bijection onto the actual triangle, before introducing any moduli topology or atlas. -/
theorem triangleClassEvaluation_bijective (i : Fin 3) :
    Function.Bijective (DiscModuli.eval (L := triangle) (J := triangleProductStructure)
      (k := 1) (B := trineDiagonalBasis i) 0) := by
  constructor
  · intro u v huv
    let x : DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) (DiscModuli.eval 0 u) := ⟨u, rfl⟩
    let y : DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) (DiscModuli.eval 0 u) := ⟨v, huv.symm⟩
    exact congrArg Subtype.val
      ((Native.Slice.Block.subsingleton_triangleClassFiber i _).elim x y)
  · intro p
    let x := (triangleClassFibreUnique i p).default
    exact ⟨x.val, x.property⟩

/-- DS02/AD03, adaptation. Evaluation itself gives the equivalence from the actual
one-marked diagonal-class J0 quotient to the triangle boundary label. -/
def triangleClassModuliEquiv (i : Fin 3) :
    DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) ≃ triangle :=
  Equiv.ofBijective (DiscModuli.eval 0) (triangleClassEvaluation_bijective i)

/-- DS02/AD03, adaptation. Two normalized actual J0 representatives in the same class
through the same boundary point agree on the whole closed source. -/
theorem triangleNormalized_eqOn_of_evaluation_eq (i : Fin 3)
    (u v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))
    (hu : TriangleMarkedNormalized i u) (hv : TriangleMarkedNormalized i v)
    (he : u.map.val.eval (u.mark 0) = v.map.val.eval (v.mark 0)) :
    Set.EqOn u.map.val v.map.val closedDisc := by
  apply (triangleModuli_eq_iff_eqOn_of_normalized i u v hu hv).1
  exact (triangleClassEvaluation_bijective i).1 he

/-- DS02/AD03, adaptation. The actual full Maslov-two triangle evaluation fibre is
exhaustively equivalent to the three diagonal classes, at every boundary point. -/
def triangleEvaluationFibreEquiv (p : triangle) : TriangleEvaluationFibre p ≃ Fin 3 := by
  let (i : Fin 3) := triangleClassFibreUnique i p
  exact (triangleEvaluationPartition triangle_product_maslovTwo_support).symm.trans
    (Equiv.sigmaUnique (Fin 3) _)

/-- DS02/AD03, adaptation. The exhaustive equivalence preserves each actual integral
relative class, including its sign convention. -/
theorem triangleEvaluationFibreEquiv_class (p : triangle) (u : TriangleEvaluationFibre p) :
    triangleEvaluationClass p u = trineDiagonalBasis (triangleEvaluationFibreEquiv p u) := by
  let e := triangleEvaluationPartition (J := triangleProductStructure) (p := p)
    triangle_product_maslovTwo_support
  have h := congrArg (fun v : TriangleEvaluationFibre p ↦ v.1.val) (e.apply_symm_apply u)
  change trineDiagonalBasis (e.symm u).1 = u.1.val at h
  exact h.symm

/-- DS02, adaptation. Each actual classwise mod-two evaluation fibre count is one, with
no regularity, compactness or comparison premise. -/
theorem triangleEvaluationCount_eq_one (p : triangle) (i : Fin 3) :
    triangleEvaluationCount triangleProductStructure p i = 1 := by
  change (Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
    (trineDiagonalBasis i) p) : ZMod 2) = 1
  rw [Native.Slice.Block.card_triangleClassFiber]
  rfl

/-- DS02/AD03, adaptation. The entire actual unweighted J0 curvature cycle has unit
coefficient on each of the three classified diagonal classes. -/
theorem triangleEvaluationCycle_eq_sum (p : triangle) :
    triangleEvaluationCycle p =
      ∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i) 1 := by
  rw [triangleEvaluationCycle_eq]
  simp_rw [triangleEvaluationCount_eq_one]

/-- DS02/AD03, adaptation. Each actual finite-disc boundary sweep is the nonzero
mod-two boundary of that diagonal class. -/
theorem triangleSweepClass_eq_boundary (p : triangle) (i : Fin 3) :
    V2.triangleSweepClass triangleProductStructure p i = trineDiscBoundaryModTwo i := by
  rw [V2.triangleSweepClass_eq, triangleEvaluationCount_eq_one, one_smul]

/-- AD03/AD04, adaptation. The classwise sum of actual J0 disc boundaries, using actual
marked-disc quotient representatives. This does not assert a two-marked pushforward. -/
def triangleBoundaryCycle (p : triangle) (B : IntegralTrineRelativeSecondHomology) :
    TrineModTwoH₁ := by
  classical
  let := Fintype.ofFinite (TriangleEvaluationFibre p)
  exact ∑ u : TriangleEvaluationFibre p, if triangleEvaluationClass p u = B then
    V2.triangleDiscBoundary (Quotient.out u.2.val).map.val else 0

/-- AD03/AD04, adaptation. The actual boundary sum has the exact classwise comparison
required by `TriangleMarkedCycleComparison`. Native fundamental-cycle realization is
separate and is not inferred from finite-orbit classification. -/
theorem triangleMarkedCycleComparison_boundaryCycle (p : triangle) :
    TriangleMarkedCycleComparison (triangleBoundaryCycle p) p := by
  classical
  let := Fintype.ofFinite (TriangleEvaluationFibre p)
  intro B
  let (i : Fin 3) := Fintype.ofFinite
    (DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) p)
  let e := triangleEvaluationPartition (J := triangleProductStructure) (p := p)
    triangle_product_maslovTwo_support
  change (∑ u : TriangleEvaluationFibre p, if triangleEvaluationClass p u = B then
    V2.triangleDiscBoundary (Quotient.out u.2.val).map.val else 0) = _
  rw [← Fintype.sum_equiv e
    (fun u ↦ if trineDiagonalBasis u.1 = B then
      V2.triangleDiscBoundary (Quotient.out u.2.val).map.val else 0) _ (fun _ ↦ rfl),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hboundary (u : DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p) :
      V2.triangleDiscBoundary (Quotient.out u.val).map.val = trineDiscBoundaryModTwo i :=
    V2.triangleDiscBoundary_eq _ (Quotient.out u.val).class_eq
  have hcard : Fintype.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p) = 1 := by
    simpa only [Nat.card_eq_fintype_card] using Native.Slice.Block.card_triangleClassFiber i p
  rw [triangleSweepClass_eq_boundary]
  by_cases hB : B = trineDiagonalBasis i
  · simp [hB, hboundary, hcard]
  · simp [hB, Ne.symm hB]

/-- AD04, adaptation. Class-preserving enumeration of all nullary configurations by
the three diagonal classes supplies an exhaustive comparison with the actual J0 fibre.
The enumeration and absence of other outputs remain explicit geometric hypotheses. -/
theorem triangleNullaryRealization_of_enumeration
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology) (p : triangle)
    (hempty : ∀ z : Fin 4, z ≠ 0 → IsEmpty (D.moduli 0 ![] z))
    (e : D.moduli 0 ![] 0 ≃ Fin 3)
    (hclass : ∀ u, D.relClass 0 ![] 0 u = trineDiagonalBasis (e u)) :
    TriangleNullaryRealization D p := by
  refine ⟨hempty, e.trans (triangleEvaluationFibreEquiv p).symm, fun u ↦ ?_⟩
  change D.relClass 0 ![] 0 u =
    triangleEvaluationClass p ((triangleEvaluationFibreEquiv p).symm (e u))
  rw [triangleEvaluationFibreEquiv_class, Equiv.apply_symm_apply, hclass]

/-- AD04, adaptation. The same exhaustive three-class enumeration proves the left,
fibre-equivalence branch of `TriangleNullaryComparison`; no cobordism is needed. -/
theorem triangleNullaryComparison_of_enumeration
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology) (p : triangle)
    (hempty : ∀ z : Fin 4, z ≠ 0 → IsEmpty (D.moduli 0 ![] z))
    (e : D.moduli 0 ![] 0 ≃ Fin 3)
    (hclass : ∀ u, D.relClass 0 ![] 0 u = trineDiagonalBasis (e u)) :
    TriangleNullaryComparison D p :=
  Or.inl (triangleNullaryRealization_of_enumeration D p hempty e hclass)

end JainFirst.PaperFaithful.Pearl2
