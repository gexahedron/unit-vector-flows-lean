module

public import JainFirst.BarSuffixClosureGrading
public import JainFirst.BarSuffixClosureMaurerCartan
import all JainFirst.ParityBarFactorization
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityTwoSidedBar
import all JainFirst.BarSuffixEquationsCoordinates
import all JainFirst.TwistedComplexShifts

/-!
# Ordered Maurer–Cartan suffix complexes with strict units

The homogeneous filtration basis makes the scalar differential and deletion separately
triangular. The suffix identities then prove Maurer–Cartan for their sum with the strict
unit. Both the outgoing column and the incoming row on finite even chains are even.
Closedness and the equality of composition with evaluation remain separate proof obligations.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A X : O)

/-- There is an ordered homogeneous suffix basis for which the actual strict-unit twisting
matrix is triangular, has the required degrees, and satisfies Maurer–Cartan. -/
theorem exists_ordered_suffix_maurerCartan (U : C.StrictUnits) (N : ℕ)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)] :
    ∃ (l : ℕ) (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A X N))
      (s : Fin l → ZMod 2),
      (∀ i, b i ∈ (suffixGrading X A X N).piece (-s i)) ∧
      (∀ i j, j ≤ i → suffixTwisting X A X C b (U.unit A) i j = 0) ∧
      (∀ i j, suffixTwisting X A X C b (U.unit A) i j ∈
        (Q.grading A A).piece (1 + s j - s i)) ∧
      ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
        (suffixTwisting X A X C b (U.unit A)) i j = 0 := by
  obtain ⟨l, b, s, weight, hb, hw, hpos, hmem, hd⟩ :=
    exists_ordered_suffix_basis X A X C N
  have hr : ∀ i j, j ≤ i → suffixDeletion X A X b i j = 0 :=
    coaction_triangular_of_lowers_filtration b _ weight hw (fun i ↦ (hpos i).1) hmem
      (stripSuffix X A X N)
      (coaction_lowers_refinement (suffixLengthFlag X A X N)
        (suffixLengthFlag_antitone X A X N) (suffixDifferential X A X C N)
        (stripSuffix X A X N) (stripSuffix_lowers_lengthFlag X A X N))
  refine ⟨l, b, s, hb, ?_, suffixTwisting_degree X A X C b s hb (U.unit A) (U.even A),
    maurerCartan_suffixTwisting C X A X b (strictUnitEquations_of_strictUnits U A) hd hr⟩
  intro i j hij
  rw [suffixTwisting_eq, hd i j hij, hr i j hij, zero_smul, zero_add]

variable {N l : ℕ}
  (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A X N)) (s : Fin l → ZMod 2)
  (hb : ∀ i, b i ∈ (suffixGrading X A X N).piece (-s i))
  (unit : Q.hom A A)
  (hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b unit i j = 0)
  (hDegree : ∀ i j, suffixTwisting X A X C b unit i j ∈
    (Q.grading A A).piece (1 + s j - s i))
  (hMC : ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
    (suffixTwisting X A X C b unit) i j = 0)

include hb

/-- The outgoing column of a homogeneous suffix complex is even. -/
theorem suffixOutgoing_even :
    suffixOutgoing C A X b s unit hTri hDegree hMC ∈
      OneSidedTwistedComplex.homPiece
        (suffixTwistedComplex C A X b s unit hTri hDegree hMC)
        (OneSidedTwistedComplex.single C X 0) 0 := by
  rw [OneSidedTwistedComplex.mem_homPiece_iff]
  intro i j
  change suffixOutput X A X N (b i) ∈ (Q.grading A X).piece (0 + 0 - s i)
  simpa only [add_zero, zero_sub] using suffixOutput_mem_piece X A X b
    (suffixGrading X A X N) s hb (suffixOutput_isHomogeneous X A X N) i

/-- The incoming row is even on each finite even bar cycle, with the length restriction
exactly as required by `SuffixEquations`. -/
theorem suffixIncoming_even (z : cyclesZero C X A X)
    (hz : z.val ∈ lengthFiltration X A X N) :
    suffixIncoming C A X b s unit hTri hDegree hMC z.val ∈
      OneSidedTwistedComplex.homPiece (OneSidedTwistedComplex.single C X 0)
        (suffixTwistedComplex C A X b s unit hTri hDegree hMC) 0 := by
  rw [OneSidedTwistedComplex.mem_homPiece_iff]
  intro i j
  change suffixInput X A X b z.val j ∈ (Q.grading X A).piece (0 + s j - 0)
  simpa only [zero_add, sub_zero] using
    suffixInput_even X A X b s hb z.property.1 hz j

end JainFirst.AInfinityCategory.TwoSidedBar
