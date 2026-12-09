module

public import JainFirst.BarSuffixOutgoingClosure
public import JainFirst.BarSuffixIncomingClosure
import all JainFirst.ParityBarFactorization

/-!
# Closed maps for the finite suffix factorization

Strict units and finiteness produce an actual suffix twisted complex and both closed even
endpoint maps. The equality of their twisted composition with bar evaluation is separate.
-/

public noncomputable section

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A X : O)

/-- Finiteness and strict units give the suffix complex, a closed even outgoing map,
and a closed even incoming map for every finite even bar cycle. -/
theorem exists_ordered_suffix_closed_maps (U : C.StrictUnits) (N : ℕ)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)] :
    ∃ (l : ℕ) (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A X N))
      (s : Fin l → ZMod 2)
      (hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b (U.unit A) i j = 0)
      (hDegree : ∀ i j, suffixTwisting X A X C b (U.unit A) i j ∈
        (Q.grading A A).piece (1 + s j - s i))
      (hMC : ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
        (suffixTwisting X A X C b (U.unit A)) i j = 0),
      let S := OneSidedTwistedComplex.single C X 0
      let T := suffixTwistedComplex C A X b s (U.unit A) hTri hDegree hMC
      suffixOutgoing C A X b s (U.unit A) hTri hDegree hMC ∈ closedEven C T S ∧
        ∀ z : cyclesZero C X A X, z.val ∈ lengthFiltration X A X N →
          suffixIncoming C A X b s (U.unit A) hTri hDegree hMC z.val ∈ closedEven C S T := by
  obtain ⟨l, b, s, hTri, hDegree, hMC, hb, hr, hg⟩ :=
    exists_ordered_suffix_outgoing C A X U N
  refine ⟨l, b, s, hTri, hDegree, hMC, hg, ?_⟩
  intro z hz
  exact ⟨suffixIncoming_even C A X b s hb (U.unit A) hTri hDegree hMC z hz,
    LinearMap.mem_ker.mpr (suffixIncoming_closed C A X b s (U.unit A) hTri hDegree hMC
      (strictUnitEquations_of_strictUnits U A) hr z hz)⟩

end JainFirst.AInfinityCategory.TwoSidedBar
