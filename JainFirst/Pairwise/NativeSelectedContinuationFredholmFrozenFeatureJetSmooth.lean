module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFeatureJet
import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.StripDomain

/-! The retained full chord feature and its one-sided first jet are both
smooth on the original closed width. No smooth extension through the
time boundaries is needed by the signed end proof. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem closedFrozenFeatureJet_contDiffOn (χ : ℝ → X)
    (hχ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ χ z.2) Floer.closedStrip) :
    ContDiffOn ℝ ∞ (closedFrozenFeatureJet χ) (Icc (0 : ℝ) 1) := by
  let f (z : ℝ × ℝ) := χ z.2
  have hArg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((0 : ℝ),t)) (Icc (0 : ℝ) 1) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hIn : MapsTo (fun t : ℝ ↦ ((0 : ℝ),t)) (Icc (0 : ℝ) 1) Floer.closedStrip :=
    fun t ht ↦ ht
  have hf : ContDiffOn ℝ ∞ (fun t : ℝ ↦ f (0,t)) (Icc (0 : ℝ) 1) := hχ.comp hArg hIn
  have hd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ fderivWithin ℝ f Floer.closedStrip (0,t))
    (Icc (0 : ℝ) 1) := (hχ.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)).comp hArg hIn
  exact hf.prodMk hd

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
