module

public import JainFirst.Floer.DiscPotential
import all JainFirst.Floer.Disc
import all JainFirst.Floer.DiscPotential

/-! Mark the exact original minimal disc at its actual attachment. The
result belongs to the original evaluation fibre, without normalizing or
changing the disc, the marked point, or its integral class. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M}

theorem original_disc_at_literal_mark_in_native_fibre
    (μ : DiscClass L → ℤ) (d : HolomorphicDisc I L J) (hμ : μ d.val.relClass = 2)
    (p : discBoundary) (y : L) (hEval : d.val p = y.val) :
    ∃ f : MaslovTwoEvaluationFiber J μ y, ∃ w : MarkedDisc J 1 f.1.val,
      w.map = d ∧ w.mark 0 = p ∧
      (Quotient.mk _ w : DiscModuli J 1 f.1.val) = f.2.val := by
  let w : MarkedDisc J 1 d.val.relClass :=
    ⟨d,rfl,⟨fun _ ↦ p,fun i j _ ↦ Subsingleton.elim i j⟩⟩
  have hMarked : DiscModuli.eval 0 (Quotient.mk _ w : DiscModuli J 1 d.val.relClass) = y := by
    apply Subtype.ext
    exact hEval
  let f : MaslovTwoEvaluationFiber J μ y := ⟨⟨d.val.relClass,hμ⟩,⟨Quotient.mk _ w,hMarked⟩⟩
  exact ⟨f,w,rfl,rfl,rfl⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.original_disc_at_literal_mark_in_native_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.original_disc_at_literal_mark_in_native_fibre
