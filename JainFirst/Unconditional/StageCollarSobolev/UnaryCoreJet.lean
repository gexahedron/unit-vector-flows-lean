module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryData
public import JainFirst.Unconditional.StageCollarSobolev.UnaryWeightRatio
public import JainFirst.NativeInterface.V2.StripSpaces

/-! The exact physical relation of all three raw components on the same
source, even at the boundary. The weight ratio acts only after taking
both actual derivatives. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip
open JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pull a smooth native field back along the original full chart.
Both directional derivatives are literally within the original physical
source, and no differentiability of the scalar weight at s=0 is needed. -/
theorem unary_polygonJet_eq_original_stripJet (d : PolygonDomain 1) (δ : ℝ)
    {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    weightedJet (originalUnarySobolevData d δ) d ξ (unaryFullStripChart d z) =
      unaryWeightRatio δ z • stripJet δ (ξ ∘ unaryFullStripChart d) z := by
  have h₁ := originalUnarySourceFrame_rawJet d hξ hz (1, 0)
  have h₂ := originalUnarySourceFrame_rawJet d hξ hz (0, 1)
  unfold weightedJet stripJet originalUnarySobolevData
  dsimp only [Function.comp_apply]
  rw [h₁, h₂, smul_smul, unaryWeightRatio_raw, unaryCollarWeight,
    unaryStripCoordinate_chart d hz]

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unary_polygonJet_eq_original_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unary_polygonJet_eq_original_stripJet
