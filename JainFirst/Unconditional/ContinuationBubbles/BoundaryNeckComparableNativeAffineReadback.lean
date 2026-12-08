module

public import JainFirst.StableExtraction3PlaneRescaling
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingAffine

/-! The upper edge's half-turn has signed real dilation `-d`; the
unmodified native area factor is still `d²`. -/

@[expose] public noncomputable section

open Complex Function
namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationRemovable StableExtraction
set_option autoImplicit false

theorem boundarySourceAffine_comp_planeRescale (top : Bool) (s : ℝ × ℝ) (c : ℂ) (d : ℝ) :
    boundarySourceAffine top s ∘ planeRescale c d =
      Complex.equivRealProdCLM ∘ planeRescale
        (Complex.equivRealProdCLM.symm (boundarySourceAffine top s c)) (if top then -d else d) := by
  funext z
  apply Prod.ext <;>
    cases top <;> simp [boundarySourceAffine,boundarySourceLinear_apply,planeRescale] <;> ring

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundarySourceAffine_comp_planeRescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundarySourceAffine_comp_planeRescale
