module

public import JainFirst.BarSuffixClosedMaps
public import JainFirst.BarSuffixCompositionPaths
import all JainFirst.ParityBarFactorization

/-!
# The finite suffix equations from strict units

The ordered homogeneous basis, Maurer–Cartan equation, both closed even maps, and the
composition identity are proved for the actual finite suffix construction. This discharges
the `hSuffix` premise of the bar-factorization theorems. Realization in a triangulated
category is a separate requirement.
-/

public noncomputable section

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A X : O)

/-- Strict units and finite Hom modules imply all equations of the finite suffix
factorization, without additional matrix or differential hypotheses. -/
theorem suffixEquations_of_strictUnits (U : C.StrictUnits) (N : ℕ)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)] :
    SuffixEquations C A X (U.unit A) N := by
  obtain ⟨l, b, s, hTri, hDegree, hMC, hb, hr, hg⟩ :=
    exists_ordered_suffix_outgoing C A X U N
  have hunit := strictUnitEquations_of_strictUnits U A
  refine ⟨l, b, s, hTri, hDegree, hMC, hg, ?_⟩
  intro z hz
  refine ⟨⟨suffixIncoming_even C A X b s hb (U.unit A) hTri hDegree hMC z hz,
    LinearMap.mem_ker.mpr
      (suffixIncoming_closed C A X b s (U.unit A) hTri hDegree hMC hunit hr z hz)⟩, ?_⟩
  exact composeThrough_suffix_eq_evaluate C A X b s (U.unit A) hTri hDegree hMC
    hunit hr z.val hz

end JainFirst.AInfinityCategory.TwoSidedBar
