module

public import JainFirst.Unconditional.FixedContinuationChain.SquareIndex
public import JainFirst.Unconditional.CrossBlock.Energy.ChainIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore

/-! The boundary of each lifted square uses the same fixed path at a common
end. The lifted faces and the numerical corrections telescope separately.
This is the relative chain argument of CrossBlock.Energy.ChainIndex
with variable end paths and independent level equations. -/


@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct

open JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace
set_option Elab.async false
set_option maxHeartbeats 6900000

variable {D : Type} [Fintype D] {L : Bool → Set (Xₘ D)} (C : MixedStageCobordismRelativeSections D L)

theorem matched_indices {N : ℕ}
    (u : C(I × I, Xₘ D)) (v : Fin (N+1) → C(I × I, Xₘ D))
    (hu₀ : ∀ s, u (s,0) ∈ L false) (hu₁ : ∀ s, u (s,1) ∈ L true)
    (hv₀ : ∀ i s, v i (s,0) ∈ L false) (hv₁ : ∀ i s, v i (s,1) ∈ L true)
    (x : Bool → I → Xₘ D) (y : Fin (N+1) → Bool → I → Xₘ D)
    (cost : Bool → ℝ) (cost' : Fin (N+1) → Bool → ℝ) (k : ℤ) (l : Fin (N+1) → ℤ)
    (hu : SquareIndex C u x cost k) (hv : ∀ i, SquareIndex C (v i) (y i) (cost' i) (l i))
    (hx₀ : y 0 false = x false) (hx₁ : y (Fin.last N) true = x true)
    (hm : ∀ i : Fin N, y i.castSucc true = y i.succ false)
    (hc₀ : cost' 0 false = cost false) (hc₁ : cost' (Fin.last N) true = cost true)
    (hcm : ∀ i : Fin N, cost' i.castSucc true = cost' i.succ false)
    (B : (PolygonClass.boundary (X := TopCat.of (Xₘ D)) L).ker)
    (hB : B.val = signedSquareClass L false true u hu₀ hu₁ -
      ∑ i, signedSquareClass L false true (v i) (hv₀ i) (hv₁ i)) :
    k - ∑ i, l i = C.maslov B := by
  obtain ⟨f, hpf, hf₀, hf₁, hfl, hfr, hfI⟩ := hu
  unfold SquareIndex at hv
  choose g hpg hg₀ hg₁ hgl hgr hgI using hv
  have hleft (t : I) : TopPair.Hom.fst f (0,t) = TopPair.Hom.fst (g 0) (0,t) := by
    rw [hfl,hgl,hx₀]
  have hright (t : I) : TopPair.Hom.fst f (1,t) = TopPair.Hom.fst (g (Fin.last N)) (1,t) := by
    rw [hfr,hgr,hx₁]
  have hmatch (i : Fin N) (t : I) :
      TopPair.Hom.fst (g i.castSucc) (1,t) = TopPair.Hom.fst (g i.succ) (0,t) := by
    rw [hgr,hgl,hm]
  have hends := squareVerticalChain_telescope (Y := TopCat.of (DetCore D).TotalSpace)
    (TopPair.Hom.fst f).hom (fun i ↦ (TopPair.Hom.fst (g i)).hom) hleft hright hmatch
  have hW := closedLabelledThomWinding_signedSquare_sub_sum (X := TopCat.of (Xₘ D)) (DetCore D)
    L (fun b p ↦ C.value b p) C.continuous_value C.ne_zero false true u v hu₀ hu₁ hv₀ hv₁
    B hB f g hpf hpg hf₀ hf₁ hg₀ hg₁ hends
  have hMaslov : C.maslov B = complexLineSectionWinding f orientedSquareRelativeClass -
        ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass := by
    unfold MixedStageCobordismRelativeSections.maslov
    exact hW
  have hK : (∑ i, (cost' i true - cost' i false)) = cost true - cost false := by
    rw [sum_end_differences (fun i ↦ cost' i false) (fun i ↦ cost' i true) hcm,hc₁,hc₀]
  have hSum : (∑ i, (l i : ℝ) * (2 * Real.pi)) =
      (∑ i, (complexLineSectionWinding (g i) orientedSquareRelativeClass : ℝ) * (2 * Real.pi)) -
        (cost true - cost false) := by
    rw [← hK, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hgI i]
    ring
  have hReal : ((k - ∑ i, l i : ℤ) : ℝ) =
      ((complexLineSectionWinding f orientedSquareRelativeClass -
        ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass : ℤ) : ℝ) := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    apply mul_right_cancel₀ hpi.ne'
    push_cast
    rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, hSum, hfI]
    ring
  rw [hMaslov]
  exact_mod_cast hReal

end JainFirst.Unconditional.FixedContinuationChain
